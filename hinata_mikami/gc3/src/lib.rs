//! A mark-and-sweep collector for nodes with any number of outgoing edges.
//!
//! Register external roots with [Collector::try_add_root] and release them with
//! [Collector::try_remove_root]. Call [Collector::collect] after releasing all roots to
//! reclaim all node allocations before dropping the collector.
#![feature(register_tool, custom_inner_attributes, stmt_expr_attributes)]
#![register_tool(rr)]
#![rr::include("stdlib")]
#![rr::include("option")]
#![rr::include("ptr")]
#![rr::include("mem")]
#![rr::include("rr_internal")]
#![rr::import("hinata_mikami.extra_proofs.gc", "heap_lemmas")]
#![rr::import("hinata_mikami.extra_proofs.gc", "gc_defs")]
#![rr::import("hinata_mikami.extra_proofs.gc", "sweep_contract")]
#![rr::import("hinata_mikami.extra_proofs.gc", "deallocation")]
#![rr::import("hinata_mikami.gc3.theories", "graph")]
#![rr::import("hinata_mikami.gc3.theories", "edges")]
#![rr::import("hinata_mikami.gc3.theories", "roots")]
#![rr::import("hinata_mikami.gc3.theories", "allocations")]
#![rr::import("hinata_mikami.gc3.theories", "root_counts")]
#![rr::import("hinata_mikami.gc3.theories", "sweep_list")]

use std::ptr;

pub struct Node {
    pub value: i32,
    edges: *mut Edge,
    marked: bool,
    root_count: usize,
    // Links allocations in the collector's allocation list.
    alloc_next: *mut Node,
}

struct Edge {
    target: *mut Node,
    next: *mut Edge,
}

// The caller owns a nonempty block allocated by the Global allocator.
#[rr::code_shim("dealloc_storage_def")]
#[rr::params("b" : "{rt_of T}")]
#[rr::requires("Hnonempty" : "0 < ly_size {ly_of T}")]
#[rr::requires(#type "ptr" : "b" @ "{T}")]
#[rr::requires(#iris "freeable_nz ptr (ly_size {ly_of T}) 1 HeapAlloc")]
#[rr::ensures(#iris "alloc_dead ptr")]
#[rr::returns("()")]
unsafe fn dealloc_storage<T>(ptr: *mut T) {
    const { assert!(!std::mem::needs_drop::<T>()) };
    unsafe { std::alloc::dealloc(ptr.cast(), std::alloc::Layout::new::<T>()) };
}

impl Node {
    #[rr::params("node" : "loc", "v" : "(Z * Z)", "edges" : "loc", "link" : "loc", "kept" : "loc")]
    #[rr::args("node", "kept")]
    #[rr::requires(#type "node" : "-[#(v.1); #edges; #true; #(v.2); #link]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#(v.1); #edges; #false; #(v.2); #kept]" @ "(Node_ty <INST!>)")]
    #[rr::returns("()")]
    unsafe fn link_survivor(node: *mut Self, kept: *mut Self) {
        unsafe {
            (*node).marked = false;
            (*node).alloc_next = kept;
        }
    }

    #[rr::params("node" : "loc", "v" : "(Z * Z)", "edges" : "loc", "mark" : "bool", "link" : "loc")]
    #[rr::args("node")]
    #[rr::requires(#type "node" : "-[#(v.1); #edges; #mark; #(v.2); #link]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#(v.1); #edges; #mark; #(v.2); #link]" @ "(Node_ty <INST!>)")]
    #[rr::returns("*[mark; link; edges]")]
    unsafe fn scan_allocation(node: *mut Self) -> (bool, *mut Self, *mut Edge) {
        unsafe { ((*node).marked, (*node).alloc_next, (*node).edges) }
    }

    #[rr::params("node" : "loc", "v" : "(Z * Z)", "edges" : "loc", "old" : "bool", "link" : "loc")]
    #[rr::args("node")]
    #[rr::requires(#type "node" : "-[#(v.1); #edges; #old; #(v.2); #link]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#(v.1); #edges; #true; #(v.2); #link]" @ "(Node_ty <INST!>)")]
    #[rr::returns("*[old; edges]")]
    unsafe fn discover(node: *mut Self) -> (bool, *mut Edge) {
        unsafe {
            let old = (*node).marked;
            (*node).marked = true;
            (old, (*node).edges)
        }
    }
}

impl Edge {
    #[rr::params("cell" : "loc", "target" : "loc", "next" : "loc")]
    #[rr::args("cell")]
    #[rr::requires(#type "cell" : "-[#target; #next]" @ "(Edge_ty <INST!>)")]
    #[rr::ensures(#type "cell" : "-[#target; #next]" @ "(Edge_ty <INST!>)")]
    #[rr::returns("*[target; next]")]
    unsafe fn read(cell: *mut Self) -> (*mut Node, *mut Self) {
        unsafe { ((*cell).target, (*cell).next) }
    }
}

#[rr::params("target" : "loc", "next" : "loc")]
#[rr::args("target", "next")]
#[rr::exists("cell" : "loc")]
#[rr::ensures(#type "cell" : "-[#target; #next]" @ "(Edge_ty <INST!>)")]
#[rr::ensures(#iris "freeable_nz cell (ly_size (use_layout_alg' Edge_sls)) 1 HeapAlloc")]
#[rr::ensures("Hnonnull" : "loc_a cell ≠ 0")]
#[rr::returns("cell")]
fn make_edge(target: *mut Node, next: *mut Edge) -> *mut Edge {
    Box::into_raw(Box::new(Edge { target, next }))
}

#[rr::params("chain" : "list edge_entry", "cursor" : "loc")]
#[rr::args("cursor")]
#[rr::requires("Hhead" : "cursor = edge_head chain")]
#[rr::requires(#iris "owned_edges π Edge_sls chain")]
#[rr::ensures(#iris "dead_edges chain")]
#[rr::returns("()")]
unsafe fn drop_edges(mut cursor: *mut Edge) {
    while !cursor.is_null() {
        let _ = #[rr::exists("i" : "nat")]
        #[rr::inv_var("cursor" : "#(edge_head (drop i chain))")]
        #[rr::inv("Hindex" : "(i ≤ length chain)%nat")]
        #[rr::inv(#iris "owned_edges π Edge_sls (drop i chain) ∗ dead_edges (take i chain)")]
        #[rr::ignore]
        || {};

        let (_, next) = unsafe { Edge::read(cursor) };
        unsafe { dealloc_storage(cursor) };
        cursor = next;
    }
}

/// Manages node allocations and collects those unreachable from registered roots.
#[rr::refined_by("(vals, locs, nexts, marks)"
    : "(list (Z * Z) * list loc * list (list edge_entry) * list bool)")]
#[rr::depends_on(Node, Edge)]
#[rr::inv("Hlen_locs" : "length locs = length vals")]
#[rr::inv("Hlen_nexts" : "length nexts = length vals")]
#[rr::inv("Hlen_marks" : "length marks = length vals")]
#[rr::inv("Hnext_valid" : "Forall (edges_valid locs) nexts")]
#[rr::inv(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
#[rr::inv("Hnodup_locs" : "NoDup locs")]
#[rr::inv("Hnot_null" : "Forall (λ l, l.(loc_a) ≠ 0) locs")]
pub struct Collector {
    #[rr::field("#(allocation_head locs)")]
    head: *mut Node,
}

#[rr::params("v" : "Z", "link" : "loc")]
#[rr::args("v", "link")]
#[rr::requires("MinInt i32 ≤ v")]
#[rr::requires("v ≤ MaxInt i32")]
#[rr::exists("l" : "loc")]
#[rr::returns("l")]
#[rr::ensures(#type "l" : "-[#v; #NULL_loc; #false; #0; #link]" @ "(Node_ty <INST!>)")]
#[rr::ensures(#iris "freeable_nz l (ly_size (use_layout_alg' Node_sls)) 1 HeapAlloc")]
#[rr::ensures("l.(loc_a) ≠ 0")]
#[rr::ensures("MinInt usize ≤ l.(loc_a)")]
#[rr::ensures("l.(loc_a) ≤ MaxInt usize")]
fn make_node(v: i32, link: *mut Node) -> *mut Node {
    let node = Box::new(Node {
        value: v,
        edges: ptr::null_mut(),
        marked: false,
        root_count: 0,
        alloc_next: link,
    });
    Box::into_raw(node)
}

impl Collector {
    #[rr::returns("([], [], [], [])")]
    pub fn new() -> Self {
        Collector {
            head: ptr::null_mut(),
        }
    }

    #[rr::params("h", "v" : "Z")]
    #[rr::args("h", "v")]
    #[rr::requires("MinInt i32 ≤ v")]
    #[rr::requires("v ≤ MaxInt i32")]
    #[rr::exists("ptr" : "loc")]
    #[rr::returns("ptr")]
    #[rr::observe("h.ghost" : "
        let '(vals, locs, nexts, marks) := h.cur in
        ((v, 0) :: vals, ptr :: locs, [] :: nexts, false :: marks)
    ")]
    #[rr::ensures("ptr.(loc_a) ≠ 0")]
    pub fn alloc(&mut self, value: i32) -> *mut Node {
        let node = make_node(value, self.head);
        self.head = node;
        node
    }

    /// Prepends one outgoing reference. A null target is ignored during marking.
    ///
    /// # Safety
    ///
    /// All non-null pointers must be live and issued by this collector. The source must be non-null.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "old" : "list edge_entry", "target" : "loc")]
    #[rr::args("collector" @ "alias_ref_t", "node", "target")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hedges" : "nexts !! i = Some old")]
    #[rr::requires("Htarget" : "valid_target locs target")]
    #[rr::exists("cell" : "loc")]
    #[rr::ensures(#type "collector" : "(vals, locs, <[i := (cell, target) :: old]> nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::returns("()")]
    pub unsafe fn add_next(&mut self, node: *mut Node, target: *mut Node) {
        unsafe { (*node).edges = make_edge(target, (*node).edges) };
    }

    /// Clears the outgoing references and frees their storage.
    ///
    /// # Safety
    ///
    /// All non-null pointers must be live and issued by this collector. The source must be non-null.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "old" : "list edge_entry")]
    #[rr::args("collector" @ "alias_ref_t", "node")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hedges" : "nexts !! i = Some old")]
    #[rr::ensures(#type "collector" : "(vals, locs, <[i := []]> nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::ensures(#iris "dead_edges old")]
    #[rr::returns("()")]
    pub unsafe fn clear_nexts(&mut self, node: *mut Node) {
        let old = unsafe { (*node).edges };
        unsafe {
            (*node).edges = ptr::null_mut();
            drop_edges(old);
        }
    }

    /// Replaces the outgoing references with two entries. Null targets are ignored during marking.
    ///
    /// # Safety
    ///
    /// All non-null pointers must be live and issued by this collector. The source must be non-null.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "old" : "list edge_entry", "left_target" : "loc", "right_target" : "loc")]
    #[rr::args("collector" @ "alias_ref_t", "node", "left_target", "right_target")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hedges" : "nexts !! i = Some old")]
    #[rr::requires("Hleft" : "valid_target locs left_target")]
    #[rr::requires("Hright" : "valid_target locs right_target")]
    #[rr::exists("first" : "loc", "second" : "loc")]
    #[rr::ensures(#type "collector" : "(vals, locs, <[i := [(first, left_target); (second, right_target)]]> nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::ensures(#iris "dead_edges old")]
    #[rr::returns("()")]
    pub unsafe fn set_nexts(
        &mut self,
        node: *mut Node,
        left_target: *mut Node,
        right_target: *mut Node,
    ) {
        unsafe {
            self.clear_nexts(node);
            self.add_next(node, right_target);
            self.add_next(node, left_target);
        }
    }

    /// Adds an external root reference. Returns false if the count is already maximal.
    ///
    /// # Safety
    ///
    /// The pointer must be live and issued by this collector.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "payload" : "(Z * Z)")]
    #[rr::args("collector" @ "alias_ref_t", "node")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hpayload" : "vals !! i = Some payload")]
    #[rr::ensures(#type "collector" :
        "(<[i := change_root_payload true payload]> vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::returns("can_change_root true payload.2")]
    pub unsafe fn try_add_root(&mut self, node: *mut Node) -> bool {
        unsafe { self.change_root(node, true) }
    }

    /// Removes an external root reference. Returns false if the count is already zero.
    ///
    /// # Safety
    ///
    /// The pointer must be live and issued by this collector.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "payload" : "(Z * Z)")]
    #[rr::args("collector" @ "alias_ref_t", "node")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hpayload" : "vals !! i = Some payload")]
    #[rr::ensures(#type "collector" :
        "(<[i := change_root_payload false payload]> vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::returns("can_change_root false payload.2")]
    pub unsafe fn try_remove_root(&mut self, node: *mut Node) -> bool {
        unsafe { self.change_root(node, false) }
    }

    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool", "i" : "nat", "node" : "loc",
                 "payload" : "(Z * Z)", "add" : "bool")]
    #[rr::args("collector" @ "alias_ref_t", "node", "add")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hpayload" : "vals !! i = Some payload")]
    #[rr::ensures(#type "collector" :
        "(<[i := change_root_payload add payload]> vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::returns("can_change_root add payload.2")]
    unsafe fn change_root(&mut self, node: *mut Node, add: bool) -> bool {
        let count = unsafe { (*node).root_count };
        if add {
            if count == usize::MAX {
                return false;
            }
            unsafe { (*node).root_count = count + 1 };
        } else {
            if count == 0 {
                return false;
            }
            unsafe { (*node).root_count = count - 1 };
        }
        true
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "i" : "nat", "node" : "loc")]
    #[rr::args("node")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::exists("old" : "bool", "chain" : "list edge_entry")]
    #[rr::ensures("Hold" : "marks !! i = Some old")]
    #[rr::ensures("Hedges" : "nexts !! i = Some chain")]
    #[rr::ensures("Hedge_live" : "Forall (λ e, loc_a e.1 ≠ 0) chain")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts (<[i := true]> marks)")]
    #[rr::returns("*[old; edge_head chain]")]
    unsafe fn discover(node: *mut Node) -> (bool, *mut Edge) {
        unsafe { Node::discover(node) }
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "i" : "nat", "chain" : "list edge_entry", "j" : "nat",
                 "cursor" : "loc", "target" : "loc")]
    #[rr::args("cursor")]
    #[rr::requires("Hsource" : "(i < length vals)%nat")]
    #[rr::requires("Hedges" : "nexts !! i = Some chain")]
    #[rr::requires("Hentry" : "chain !! j = Some (cursor, target)")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::returns("*[target; edge_head (drop (S j) chain)]")]
    unsafe fn read_edge(cursor: *mut Edge) -> (*mut Node, *mut Edge) {
        unsafe { Edge::read(cursor) }
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "root" : "loc")]
    #[rr::args("root")]
    #[rr::requires("Hroot" : "valid_target locs root")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires("Hvalid" : "Forall (edges_valid locs) nexts")]
    #[rr::requires("Hnonnull" : "Forall (λ l, loc_a l ≠ 0) locs")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::exists("after" : "list bool")]
    #[rr::ensures("Htraversal" : "mark_walk locs nexts [root] marks after")]
    #[rr::ensures("Hafter_len" : "length after = length vals")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts after")]
    #[rr::returns("()")]
    unsafe fn mark_from(root: *mut Node) {
        if root.is_null() {
            return;
        }
        let (old, edges) = unsafe { Self::discover(root) };
        if old {
            return;
        }
        unsafe { Self::mark_children(edges) };
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "i" : "nat", "chain" : "list edge_entry", "cursor" : "loc")]
    #[rr::args("cursor")]
    #[rr::requires("Hsource" : "(i < length vals)%nat")]
    #[rr::requires("Hedges" : "nexts !! i = Some chain")]
    #[rr::requires("Hhead" : "cursor = edge_head chain")]
    #[rr::requires("Hedge_live" : "Forall (λ e, loc_a e.1 ≠ 0) chain")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires("Hvalid" : "Forall (edges_valid locs) nexts")]
    #[rr::requires("Hnonnull" : "Forall (λ l, loc_a l ≠ 0) locs")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::exists("after" : "list bool")]
    #[rr::ensures("Htraversal" : "mark_walk locs nexts (snd <$> chain) marks after")]
    #[rr::ensures("Hafter_len" : "length after = length vals")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts after")]
    #[rr::returns("()")]
    unsafe fn mark_children(mut cursor: *mut Edge) {
        while !cursor.is_null() {
            let _ = #[rr::exists("j" : "nat", "current" : "list bool")]
            #[rr::inv_var("cursor" : "#(edge_head (drop j chain))")]
            #[rr::inv("Hindex" : "(j ≤ length chain)%nat")]
            #[rr::inv("Hcurrent_len" : "length current = length vals")]
            #[rr::inv("Hprefix" : "mark_walk locs nexts (snd <$> take j chain) marks current")]
            #[rr::inv(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts current")]
            #[rr::ignore]
            || {};

            let (target, next) = unsafe { Self::read_edge(cursor) };
            unsafe { Self::mark_from(target) };
            cursor = next;
        }
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "i" : "nat", "node" : "loc", "payload" : "(Z * Z)")]
    #[rr::args("node")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hpayload" : "vals !! i = Some payload")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::returns("*[root_candidate node payload; allocation_next locs i]")]
    unsafe fn root_candidate(node: *mut Node) -> (*mut Node, *mut Node) {
        let root = if unsafe { (*node).root_count } > 0 {
            node
        } else {
            ptr::null_mut()
        };
        (root, unsafe { (*node).alloc_next })
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "cursor" : "loc")]
    #[rr::args("cursor")]
    #[rr::requires("Hhead" : "cursor = allocation_head locs")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires("Hvalid" : "Forall (edges_valid locs) nexts")]
    #[rr::requires("Hnonnull" : "Forall (λ l, loc_a l ≠ 0) locs")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::exists("after" : "list bool")]
    #[rr::ensures("Htraversal" : "mark_roots_rel locs nexts marks (root_scan locs vals) after")]
    #[rr::ensures("Hafter_len" : "length after = length vals")]
    #[rr::ensures(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts after")]
    #[rr::returns("()")]
    unsafe fn mark_roots(mut cursor: *mut Node) {
        while !cursor.is_null() {
            let _ = #[rr::exists("i" : "nat", "current" : "list bool")]
            #[rr::inv_var("cursor" : "#(allocation_head (drop i locs))")]
            #[rr::inv("Hindex" : "(i ≤ length locs)%nat")]
            #[rr::inv("Hcurrent_len" : "length current = length vals")]
            #[rr::inv("Hprefix" : "mark_roots_rel locs nexts marks (take i (root_scan locs vals)) current")]
            #[rr::inv(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts current")]
            #[rr::ignore]
            || {};

            let (root, next) = unsafe { Self::root_candidate(cursor) };
            unsafe { Self::mark_from(root) };
            cursor = next;
        }
    }

    #[rr::params("vals" : "list (Z * Z)", "locs" : "list loc", "nexts" : "list (list edge_entry)",
                 "marks" : "list bool", "cursor" : "loc")]
    #[rr::args("cursor")]
    #[rr::requires("Hhead" : "cursor = allocation_head locs")]
    #[rr::requires("Hlen_locs" : "length locs = length vals")]
    #[rr::requires("Hlen_nexts" : "length nexts = length vals")]
    #[rr::requires("Hlen_marks" : "length marks = length vals")]
    #[rr::requires("Hnonnull" : "Forall (λ l, loc_a l ≠ 0) locs")]
    #[rr::requires(#iris "owned_nodes3 π Node_sls Edge_sls vals locs nexts marks")]
    #[rr::ensures(#iris "
      let alive := retained locs marks in
      owned_nodes3 π Node_sls Edge_sls (retained vals marks) alive (retained nexts marks)
        (replicate (length alive) false) ∗ sweep_freed 0 locs marks ∗ swept_edges nexts marks
    ")]
    #[rr::returns("allocation_head (retained locs marks)")]
    unsafe fn sweep(mut cursor: *mut Node) -> *mut Node {
        let mut kept = ptr::null_mut();
        while !cursor.is_null() {
            let _ = #[rr::exists("i" : "nat")]
            #[rr::inv_var("cursor" : "#(allocation_head (drop i locs))")]
            #[rr::inv_var("kept" : "#(allocation_head (retained_prefix i locs marks))")]
            #[rr::inv("Hindex" : "(i ≤ length locs)%nat")]
            #[rr::inv(#iris "sweep_partition π Node_sls Edge_sls i vals locs nexts marks")]
            #[rr::ignore]
            || {};

            let (marked, next, edges) = unsafe { Node::scan_allocation(cursor) };
            if marked {
                unsafe { Node::link_survivor(cursor, kept) };
                kept = cursor;
            } else {
                unsafe {
                    drop_edges(edges);
                    dealloc_storage(cursor);
                }
            }
            cursor = next;
        }
        kept
    }

    /// Keeps the nodes reachable from a node with a positive root count.
    ///
    /// # Safety
    ///
    /// Pointers to reclaimed nodes must no longer be used.
    #[rr::raw_mut_self]
    #[rr::params("collector" : "loc", "vals" : "list (Z * Z)", "locs" : "list loc",
                 "nexts" : "list (list edge_entry)", "marks" : "list bool")]
    #[rr::args("collector" @ "alias_ref_t")]
    #[rr::requires(#type "collector" : "(vals, locs, nexts, marks)" @ "(Collector_inv_t <INST!>)")]
    #[rr::requires("Hunmarked" : "all_unmarked marks")]
    #[rr::exists("marked" : "list bool")]
    #[rr::ensures(#type "collector" : "
      let alive := retained locs marked in
      (retained vals marked, alive, retained nexts marked, replicate (length alive) false)
    " @ "(Collector_inv_t <INST!>)")]
    #[rr::ensures("length marked = length locs")]
    #[rr::ensures("forall l, reachable_counted locs nexts vals l <-> l ∈ retained locs marked")]
    #[rr::ensures(
        "
      forall l,
        reachable_counted (retained locs marked) (retained nexts marked) (retained vals marked) l <->
        reachable_counted locs nexts vals l
    "
    )]
    #[rr::ensures(#iris "sweep_freed 0 locs marked ∗ swept_edges nexts marked")]
    #[rr::returns("()")]
    pub unsafe fn collect(&mut self) {
        unsafe {
            Self::mark_roots(self.head);
            self.head = Self::sweep(self.head);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_allocations(collector: &Collector, expected: &[*mut Node]) {
        let mut cursor = collector.head;
        for &node in expected {
            assert_eq!(cursor, node);
            assert!(!cursor.is_null());
            unsafe {
                assert!(!(*cursor).marked);
                cursor = (*cursor).alloc_next;
            }
        }
        assert!(cursor.is_null());
    }

    #[test]
    fn rejects_counter_boundaries_without_changing_the_count() {
        let mut collector = Collector::new();
        let node = collector.alloc(7);
        unsafe {
            assert!(!collector.try_remove_root(node));
            assert_eq!((*node).root_count, 0);
            // Seed the maximum to exercise an otherwise impractically long sequence.
            (*node).root_count = usize::MAX;
            assert!(!collector.try_add_root(node));
            assert_eq!((*node).root_count, usize::MAX);
            assert!(collector.try_remove_root(node));
            assert_eq!((*node).root_count, usize::MAX - 1);
            (*node).root_count = 0;
            collector.collect();
        }
    }

    #[test]
    fn collects_the_union_of_reachable_nodes_from_multiple_roots() {
        let mut collector = Collector::new();
        let n = ptr::null_mut();
        let unreachable = collector.alloc(-1);
        let root = collector.alloc(0);
        let left = collector.alloc(1);
        let right = collector.alloc(2);
        let shared = collector.alloc(3);
        let disconnected = collector.alloc(-2);
        let second_root = collector.alloc(4);
        let second_child = collector.alloc(5);
        let dead_head = collector.alloc(-3);

        assert_allocations(
            &collector,
            &[
                dead_head,
                second_child,
                second_root,
                disconnected,
                shared,
                right,
                left,
                root,
                unreachable,
            ],
        );

        unsafe {
            collector.set_nexts(root, left, right);
            collector.set_nexts(left, shared, shared);
            collector.set_nexts(right, n, shared);
            collector.set_nexts(shared, root, shared);
            collector.set_nexts(unreachable, unreachable, disconnected);
            collector.set_nexts(disconnected, unreachable, root);
            collector.set_nexts(second_root, shared, second_child);
            collector.set_nexts(second_child, n, second_root);

            let third = collector.alloc(6);
            let fourth = collector.alloc(7);
            collector.add_next(root, third);
            collector.add_next(root, fourth);
            collector.add_next(root, fourth);
            assert!(collector.try_add_root(root));
            assert!(collector.try_add_root(root));
            assert!(collector.try_add_root(second_root));
            collector.collect();
            assert_allocations(
                &collector,
                &[
                    root,
                    left,
                    right,
                    shared,
                    second_root,
                    second_child,
                    third,
                    fourth,
                ],
            );
            assert_eq!((*(*root).edges).target, fourth);
            assert_eq!((*(*shared).edges).target, root);
            assert_eq!((*shared).value, 3);

            // Releasing one of two references still leaves the first node rooted.
            assert!(collector.try_remove_root(root));
            assert!(collector.try_remove_root(second_root));
            assert!(!collector.try_remove_root(second_root));
            collector.set_nexts(root, n, right);
            collector.collect();
            assert_allocations(&collector, &[shared, right, root]);

            assert!(collector.try_remove_root(root));
            collector.collect();
            assert_allocations(&collector, &[]);
            collector.collect();
            assert_allocations(&collector, &[]);
        }
    }
}
