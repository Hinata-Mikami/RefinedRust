//! A mark-and-sweep collector for a heap with two outgoing edges per node.
//!
//! Call [Heap::collect] with a null root to reclaim all node allocations
//! before dropping a heap.
#![feature(register_tool, custom_inner_attributes, stmt_expr_attributes)]
#![register_tool(rr)]
#![rr::include("stdlib")]
#![rr::include("vec")]
#![rr::include("option")]
#![rr::include("ptr")]
#![rr::include("mem")]
#![rr::include("rr_internal")]
#![rr::import("hinata_mikami.extra_proofs.gc", "heap_lemmas")]
#![rr::import("hinata_mikami.extra_proofs.gc", "gc_defs")]
#![rr::import("hinata_mikami.extra_proofs.gc", "sweep_contract")]
#![rr::import("hinata_mikami.extra_proofs.gc", "deallocation")]
#![rr::import("hinata_mikami.gc2.theories", "graph")]
#![rr::import("hinata_mikami.gc2.theories", "heap")]

use std::ptr;

// The precondition matches Rust's checked indexing operation.
#[rr::only_spec]
#[rr::requires("index < length x")]
#[rr::returns("x !!! Z.to_nat index")]
fn vec_index<T>(x: &Vec<T>, index: usize) -> &T {
    &x[index]
}

pub struct Node {
    pub value: i32,
    next_left: *mut Node,
    next_right: *mut Node,
    marked: bool,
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
    #[rr::params("node" : "loc", "v" : "Z", "ns" : "loc * loc", "old" : "bool", "mark" : "bool")]
    #[rr::args("node", "mark")]
    #[rr::requires(#type "node" : "-[#v; #(ns.1); #(ns.2); #old]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#v; #(ns.1); #(ns.2); #mark]" @ "(Node_ty <INST!>)")]
    #[rr::returns("()")]
    unsafe fn set_marked(node: *mut Self, mark: bool) {
        unsafe { (*node).marked = mark };
    }

    #[rr::params("node" : "loc", "v" : "Z", "ns" : "loc * loc", "old" : "bool")]
    #[rr::args("node")]
    #[rr::requires(#type "node" : "-[#v; #(ns.1); #(ns.2); #old]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#v; #(ns.1); #(ns.2); #true]" @ "(Node_ty <INST!>)")]
    #[rr::returns("*[old; ns.1; ns.2]")]
    unsafe fn discover(node: *mut Self) -> (bool, *mut Self, *mut Self) {
        unsafe {
            let old = (*node).marked;
            (*node).marked = true;
            (old, (*node).next_left, (*node).next_right)
        }
    }

    #[rr::params("node" : "loc", "v" : "Z", "ns" : "loc * loc", "m" : "bool",
                 "next_left" : "loc", "next_right" : "loc")]
    #[rr::args("node", "next_left", "next_right")]
    #[rr::requires(#type "node" : "-[#v; #(ns.1); #(ns.2); #m]" @ "(Node_ty <INST!>)")]
    #[rr::ensures(#type "node" : "-[#v; #next_left; #next_right; #m]" @ "(Node_ty <INST!>)")]
    #[rr::returns("()")]
    unsafe fn write_edges(node: *mut Self, next_left: *mut Self, next_right: *mut Self) {
        unsafe {
            (*node).next_left = next_left;
            (*node).next_right = next_right;
        }
    }
}

#[rr::refined_by("(vals, locs, nexts, marks)" 
    : "(list Z * list loc * list (loc * loc) * list bool)")]
#[rr::depends_on(Node)]
#[rr::inv("Hlen_locs" : "length locs = length vals")]
#[rr::inv("Hlen_nexts" : "length nexts = length vals")]
#[rr::inv("Hlen_marks" : "length marks = length vals")]
#[rr::inv("Hnext_valid" : "Forall (edges_valid locs) nexts")]
#[rr::inv(#iris "
  ([∗ list] i ↦ v ∈ vals,
    ∃ (l : loc) (n : loc * loc) (m : bool),
      ⌜locs !! i = Some l⌝ ∗
      ⌜nexts !! i = Some n⌝ ∗
      ⌜marks !! i = Some m⌝ ∗
      guarded true
        (l ◁ₗ[π, Owned]
          # -[#v; #(n.1); #(n.2); #m]
          @ ◁(Node_ty <INST!>)) ∗
      freeable_nz l (ly_size (use_layout_alg' Node_sls)) 1 HeapAlloc)
")]
#[rr::inv("Hnodup_locs" : "NoDup locs")]
#[rr::inv("Hnot_null" : "Forall (λ l, l.(loc_a) ≠ 0) locs")]
pub struct Heap {
    #[rr::field("#(<#> locs)")]
    all_nodes: Vec<*mut Node>,
}

#[rr::params("v" : "Z")]
#[rr::args("v")]
#[rr::requires("MinInt i32 ≤ v")]
#[rr::requires("v ≤ MaxInt i32")]
#[rr::exists("l" : "loc")]
#[rr::returns("l")]
#[rr::ensures(#type "l" : "-[#v; #NULL_loc; #NULL_loc; #false]" @ "(Node_ty <INST!>)")]
#[rr::ensures(#iris "freeable_nz l (ly_size (use_layout_alg' Node_sls)) 1 HeapAlloc")]
#[rr::ensures("l.(loc_a) ≠ 0")]
#[rr::ensures("MinInt usize ≤ l.(loc_a)")]
#[rr::ensures("l.(loc_a) ≤ MaxInt usize")]
fn make_node(v: i32) -> *mut Node {
    let node = Box::new(Node {
        value: v,
        next_left: ptr::null_mut(),
        next_right: ptr::null_mut(),
        marked: false,
    });
    Box::into_raw(node)
}

impl Heap {
    #[rr::returns("([], [], [], [])")]
    pub fn new() -> Self {
        Heap {
            all_nodes: Vec::new(),
        }
    }

    #[rr::params("h", "v" : "Z")]
    #[rr::args("h", "v")]
    #[rr::requires("MinInt i32 ≤ v")]
    #[rr::requires("v ≤ MaxInt i32")]
    #[rr::requires(
        "
        let '(vals, locs, nexts, marks) := h.cur in
        length locs < MaxInt usize
    "
    )]
    #[rr::requires(
        "
        let '(vals, locs, nexts, marks) := h.cur in
        size_of_array_in_bytes PtrSynType (2 * length locs) ≤ MaxInt isize
    "
    )]
    #[rr::exists("ptr" : "loc")]
    #[rr::returns("ptr")]
    #[rr::observe("h.ghost" : "
        let '(vals, locs, nexts, marks) := h.cur in
        (vals ++ [v], locs ++ [ptr], nexts ++ [(NULL_loc, NULL_loc)], marks ++ [false])
    ")]
    #[rr::ensures("ptr.(loc_a) ≠ 0")]
    pub fn alloc(&mut self, value: i32) -> *mut Node {
        let ptr = make_node(value);
        self.all_nodes.push(ptr);
        ptr
    }

    /// Replaces both outgoing references. Null denotes an absent edge.
    ///
    /// # Safety
    ///
    /// The source and every non-null target must be live pointers issued by this heap.
    #[rr::raw_mut_self]
    #[rr::params("heap" : "loc", "vals" : "list Z", "locs" : "list loc",
                 "nexts" : "list (loc * loc)", "marks" : "list bool",
                 "i" : "nat", "node" : "loc", "next_left" : "loc", "next_right" : "loc")]
    #[rr::args("heap" @ "alias_ref_t", "node", "next_left", "next_right")]
    #[rr::requires(#type "heap" : "(vals, locs, nexts, marks)" @ "(Heap_inv_t <INST!>)")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Htargets" : "edges_valid locs (next_left, next_right)")]
    #[rr::ensures(#type "heap" : "(vals, locs, <[i := (next_left, next_right)]> nexts, marks)" @ "(Heap_inv_t <INST!>)")]
    #[rr::returns("()")]
    pub unsafe fn set_nexts(
        &mut self,
        node: *mut Node,
        next_left: *mut Node,
        next_right: *mut Node,
    ) {
        unsafe { Node::write_edges(node, next_left, next_right) };
    }

    #[rr::params("vals" : "list Z", "locs" : "list loc", "nexts" : "list (loc * loc)",
                 "marks" : "list bool", "i" : "nat", "node" : "loc")]
    #[rr::args("node")]
    #[rr::requires("Hsource" : "locs !! i = Some node")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires(#iris "owned_nodes2 π Node_sls vals locs nexts marks")]
    #[rr::exists("old" : "bool", "next_left" : "loc", "next_right" : "loc")]
    #[rr::ensures("Hold" : "marks !! i = Some old")]
    #[rr::ensures("Hedges" : "nexts !! i = Some (next_left, next_right)")]
    #[rr::ensures(#iris "owned_nodes2 π Node_sls vals locs nexts (<[i := true]> marks)")]
    #[rr::returns("*[old; next_left; next_right]")]
    unsafe fn discover(node: *mut Node) -> (bool, *mut Node, *mut Node) {
        unsafe { Node::discover(node) }
    }

    #[rr::params("vals" : "list Z", "locs" : "list loc", "nexts" : "list (loc * loc)",
                 "marks" : "list bool", "root" : "loc")]
    #[rr::args("root")]
    #[rr::requires("Hroot" : "valid_target locs root")]
    #[rr::requires("Hlen" : "length locs = length vals")]
    #[rr::requires("Hmark_len" : "length marks = length vals")]
    #[rr::requires("Hvalid" : "Forall (edges_valid locs) nexts")]
    #[rr::requires("Hnonnull" : "Forall (λ l, loc_a l ≠ 0) locs")]
    #[rr::requires(#iris "owned_nodes2 π Node_sls vals locs nexts marks")]
    #[rr::exists("after" : "list bool")]
    #[rr::ensures("Htraversal" : "mark_from2 locs nexts root marks after")]
    #[rr::ensures("Hafter_len" : "length after = length vals")]
    #[rr::ensures(#iris "owned_nodes2 π Node_sls vals locs nexts after")]
    #[rr::returns("()")]
    unsafe fn mark_from(root: *mut Node) {
        if root.is_null() {
            return;
        }
        // discover:処理ノードrootをマークし，呼び出し時のマークとnext2つを返す
        let (old, next_left, next_right) = unsafe { Self::discover(root) };
        if old {
            return; // 呼び出し時点でmarked：来訪済みなので終了
        }
        // Marking before following either edge breaks cycles, including self-edges.
        // 再帰
        unsafe {
            Self::mark_from(next_left);
            Self::mark_from(next_right);
        }
    }

    #[rr::raw_mut_self]
    #[rr::params(
        "vals"  : "list Z",
        "locs"  : "list loc",
        "nexts" : "list (loc * loc)",
        "marks" : "list bool",
        "heap" : "loc"
    )]
    #[rr::args("heap" @ "alias_ref_t")]
    #[rr::requires(#type "heap" : "-[#(<#> locs)]" @ "(Heap_ty <INST!>)")]
    #[rr::requires("length locs = length vals")]
    #[rr::requires("length nexts = length vals")]
    #[rr::requires("length marks = length vals")]
    #[rr::requires("Forall (edges_valid locs) nexts")]
    #[rr::requires("NoDup locs")]
    #[rr::requires("Forall (λ l, l.(loc_a) ≠ 0) locs")]
    #[rr::requires(#iris "
    ([∗ list] i ↦ v ∈ vals,
        ∃ (l : loc) (n : loc * loc) (m : bool),
        ⌜locs !! i = Some l⌝ ∗
        ⌜nexts !! i = Some n⌝ ∗
        ⌜marks !! i = Some m⌝ ∗
        guarded true
            (l ◁ₗ[π, Owned]
            # -[#v; #(n.1); #(n.2); #m]
            @ ◁(Node_ty <INST!>)) ∗
        freeable_nz l
            (ly_size (use_layout_alg' Node_sls))
            1 HeapAlloc)
    ")]
    #[rr::requires("marks_closed2 locs nexts marks")]
    #[rr::ensures(#type "heap" :
        "-[#(<#> (keep_marked locs marks))]" @ "(Heap_ty <INST!>)")]
    #[rr::ensures(#iris "
    let vals' := keep_marked vals marks in
    let locs' := keep_marked locs marks in
    let nexts' := keep_marked nexts marks in
    let marks' := replicate (length locs') false in

    ([∗ list] i ↦ v ∈ vals',
        ∃ (l : loc) (n : loc * loc) (m : bool),
        ⌜locs' !! i = Some l⌝ ∗
        ⌜nexts' !! i = Some n⌝ ∗
        ⌜marks' !! i = Some m⌝ ∗
        guarded true
            (l ◁ₗ[π, Owned]
            # -[#v; #(n.1); #(n.2); #m]
            @ ◁(Node_ty <INST!>)) ∗
        freeable_nz l
            (ly_size (use_layout_alg' Node_sls))
            1 HeapAlloc)
    ")]
    #[rr::ensures(
        "
    let vals' := keep_marked vals marks in
    let locs' := keep_marked locs marks in
    let nexts' := keep_marked nexts marks in
    length locs' = length vals' ∧
    length nexts' = length vals' ∧
    NoDup locs' ∧
    Forall (λ l, l.(loc_a) ≠ 0) locs' ∧
    Forall (edges_valid locs') nexts'
    "
    )]
    #[rr::ensures(#iris "sweep_freed O locs marks")]
    #[rr::returns("()")]
    unsafe fn sweep(&mut self) {
        let nodes = &mut self.all_nodes;
        let mut i = nodes.len();

        while i > 0 {
            let _ = #[rr::params("γnodes" : "gname")]
            #[rr::exists("ic" : "Z")]
            #[rr::inv_var("i" : "#ic")]
            #[rr::inv_var("nodes" : "
                    # (
                        # (<#> <$#>
                            (keep_marked_suffix
                                (Z.to_nat ic)
                                locs
                                marks)),
                        γnodes
                    )
                ")]
            #[rr::inv("(0 ≤ ic ≤ length locs)%Z")]
            #[rr::inv(#iris "
                    sweep_nodes2
                        (Z.to_nat ic)
                        vals locs nexts marks
                        (λ (v : Z)
                        (l : loc) (n : loc * loc)
                        (m : bool),
                            guarded true
                                (l ◁ₗ[π, Owned]
                                    # -[#v; #(n.1); #(n.2); #m]
                                    @ (◁ (Node_ty <INST!>))) ∗
                            freeable_nz l
                                (ly_size
                                    (use_layout_alg' Node_sls))
                                1 HeapAlloc) ∗
                    sweep_freed (Z.to_nat ic) locs marks
                ")]
            #[rr::ignore]
            || {};

            i -= 1;

            let node_ptr = *vec_index(nodes, i);

            if unsafe { (*node_ptr).marked } {
                unsafe { Node::set_marked(node_ptr, false) };
            } else {
                let _ = nodes.remove(i);
                unsafe { dealloc_storage(node_ptr) };
            }
        }
    }

    /// Keeps exactly the nodes reachable from the root. A null root reclaims everything.
    ///
    /// # Safety
    ///
    /// A non-null root must be a live pointer issued by this heap. After the call,
    /// pointers to reclaimed nodes must no longer be used.
    #[rr::raw_mut_self]
    #[rr::params("heap" : "loc", "vals" : "list Z", "locs" : "list loc",
                 "nexts" : "list (loc * loc)", "marks" : "list bool", "root" : "loc")]
    #[rr::args("heap" @ "alias_ref_t", "root")]
    #[rr::requires(#type "heap" : "(vals, locs, nexts, marks)" @ "(Heap_inv_t <INST!>)")]
    #[rr::requires("Hroot" : "valid_target locs root")]
    #[rr::requires("Hunmarked" : "all_unmarked marks")]
    #[rr::exists("marked" : "list bool")]
    #[rr::ensures(#type "heap" : "
      let alive := keep_marked locs marked in
      (keep_marked vals marked, alive, keep_marked nexts marked, replicate (length alive) false)
    " @ "(Heap_inv_t <INST!>)")]
    #[rr::ensures("length marked = length locs")]
    #[rr::ensures("forall l, reachable2 locs nexts root l <-> l ∈ keep_marked locs marked")]
    #[rr::ensures(
        "
      forall l, reachable2 (keep_marked locs marked) (keep_marked nexts marked) root l <->
        reachable2 locs nexts root l
    "
    )]
    #[rr::ensures(#iris "sweep_freed 0 locs marked")]
    #[rr::returns("()")]
    pub unsafe fn collect(&mut self, root: *mut Node) {
        unsafe {
            Self::mark_from(root);
            self.sweep();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collects_a_branching_graph_with_cycles_and_shared_targets() {
        let mut heap = Heap::new();
        let n = ptr::null_mut();
        let unreachable = heap.alloc(-1);
        let root = heap.alloc(0);
        let left = heap.alloc(1);
        let right = heap.alloc(2);
        let shared = heap.alloc(3);
        let disconnected = heap.alloc(-2);

        unsafe {
            heap.set_nexts(root, left, right);
            heap.set_nexts(left, shared, shared);
            heap.set_nexts(right, n, shared);
            heap.set_nexts(shared, root, shared);
            heap.set_nexts(unreachable, unreachable, disconnected);
            heap.set_nexts(disconnected, unreachable, root);

            heap.collect(root);
            assert_eq!(heap.all_nodes, [root, left, right, shared]);
            assert_eq!((*root).next_right, right);
            assert_eq!((*shared).next_left, root);
            assert_eq!((*shared).value, 3);
            assert!(heap.all_nodes.iter().all(|&node| !(*node).marked));

            // Removing both routes to the left branch changes the next reachable set.
            heap.set_nexts(root, n, right);
            heap.collect(root);
            assert_eq!(heap.all_nodes, [root, right, shared]);
            assert!(heap.all_nodes.iter().all(|&node| !(*node).marked));

            heap.collect(n);
            assert!(heap.all_nodes.is_empty());
            heap.collect(n);
            assert!(heap.all_nodes.is_empty());
        }
    }
}
