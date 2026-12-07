# gc3 の仕様

`gc3` は、出辺を任意個持つノードに対するマーク・スイープ GC である。ノードごとの `root_count` で外部ルートを登録し、正のカウントを持つノードのいずれかから到達可能なノードを残す。各ノードの出辺リストと、`Collector` に属する全ノードの割り当てリストを使って走査する。 本書では、`Collector` が管理するノードと出辺セルの集合をヒープと呼ぶ。

## アノテーションの読み方

- `#[rr::args]` は引数に対応する論理値を指定する。`#[rr::requires]` が事前条件、`#[rr::returns]` が戻り値の論理値、`#[rr::ensures]` が戻り値に加えて保証する事後条件である。`#[rr::exists]` は、新しく割り当てたアドレスなど、実行結果に応じて決まる論理値を導入する。
- `#type` は指定した位置にある値の型・論理値と、その格納領域の所有権を記述する。`#iris` は複数の領域の所有権や解放権などを記述する。`P ∗ Q` は分離論理の結合であり、領域の排他的所有権を持つ場合は互いに重ならない資源として扱う。`[∗ list]` は各リスト要素についてこの結合を取る。
- `xs !! i = Some x` は 0 始まりの添字 `i` の値が `x` であること、`<[i := x]> xs` はその位置の更新を表す。`take i xs` と `drop i xs` はそれぞれ先頭 `i` 個の接頭辞と残りの接尾辞、`S i` は `i + 1` である。`snd <$> ns` はペアの第2成分を順に取り出したリストである。
- `loc` は由来情報 `loc_p` と数値アドレス `loc_a` を持つ。`NULL_loc` は `Loc ProvNone 0` である。`π` はスレッド識別子で、`Node_sls` と `Edge_sls` は各構造体のレイアウト仕様を表す。[`loc` と `NULL_loc`](../../theories/refinedrust/radium/loc.v#L67)

## 構造体と不変条件

### `Node`

[実装](./src/lib.rs#L26)

| フィールド | 型 | 仕様上の意味 |
| --- | --- | --- |
| `value` | `i32` | ノードが保持する値。`vals[i].1` に対応する。 |
| `edges` | `*mut Edge` | このノードの出辺リストの先頭。`edge_head nexts[i]` に対応する。 |
| `marked` | `bool` | 現在のマーク。`marks[i]` に対応する。 |
| `root_count` | `usize` | 外部ルートとしての登録数。`vals[i].2` に対応する。 |
| `alloc_next` | `*mut Node` | 割り当てリストで次に並ぶノード。`allocation_next locs i` に対応する。 |

`Node` のフィールド値と保有資源の対応は [`owned_node3`](./theories/allocations.v#L33) が与える。`owned_node3 π Node_sls Edge_sls payload l ns m link` は、位置 `l` の `Node` がフィールド順に `(payload.1, edge_head ns, m, payload.2, link)` を保持し、その格納領域、解放権、出辺リスト `ns` の全セルを所有することを表す。外部ルートの登録数は専用の API で増減する。グラフ上の出辺は `edges` からたどり、全割り当ての走査には `alloc_next` を使う。

### `Edge`

[実装](./src/lib.rs#L35)

| フィールド | 型 | 仕様上の意味 |
| --- | --- | --- |
| `target` | `*mut Node` | この出辺が指すノードまたはヌル。 |
| `next` | `*mut Edge` | 同じ出辺リストの次のセルまたはヌル。 |

1 セルの論理表現 [`edge_entry`](./theories/graph.v#L8) は `(cell, target) : loc * loc` である。`cell` は `Edge` 自体の位置であり、`target` は格納される参照先である。[`owned_edge`](./theories/edges.v#L41) は `loc_a cell ≠ 0` と、フィールド `(target, next)` を持つセルの格納領域および解放権を表す。[`owned_edges`](./theories/edges.v#L47) はリスト中の各セルについてこの所有権を持ち、添字 `j` のセルの `next` を `edge_head (drop (S j) entries)` と定める。参照先のノードは `Collector` のノード一覧で所有されるため、自己ループや同じ参照先を持つ複数のセルも表せる。

`Node` と `Edge` の型のフィールド順は Rust の宣言から `Node_ty` と `Edge_ty` に生成される。上の所有述語が、各フィールドを `Collector` の論理状態に結びつける。

### `Collector`

[構造体と `rr::inv`](./src/lib.rs#L133)

`Collector` は、割り当て済みノードの一覧を管理し、ルート登録や GC の操作を提供する。実行時に保持するフィールドは割り当てリストの先頭 `head: *mut Node` のみで、ノードと出辺セルは個別に確保される。RefinedRust 上の `Collector_inv_t` は、`head` を `allocation_head locs` に結びつけ、次の 4 リストを論理状態として持つ。

| リスト | Rocq 型 | 添字 `i` の意味 |
| --- | --- | --- |
| `vals` | `list (Z * Z)` | 値とルート登録数のペア `(value, root_count)` |
| `locs` | `list loc` | 割り当てられている `Node` の位置 |
| `nexts` | `list (list edge_entry)` | その `Node` が所有する出辺セルのリスト |
| `marks` | `list bool` | その `Node` の現在のマーク |

| 不変条件 | 内容 |
| --- | --- |
| `Hlen_locs`, `Hlen_nexts`, `Hlen_marks` | `locs`、`nexts`、`marks` はいずれも `vals` と同じ長さで、同じ添字で 1 個のノードを記述する。 |
| `Hnext_valid` | `Forall (edges_valid locs) nexts`。全出辺の参照先は `NULL_loc` またはこのヒープのノードである。 |
| `owned_nodes3 π Node_sls Edge_sls vals locs nexts marks` | `vals` の各 `i ↦ payload` について、`locs !! i = Some l`、`nexts !! i = Some ns`、`marks !! i = Some m` を満たす要素があり、`owned_node3 π Node_sls Edge_sls payload l ns m (allocation_next locs i)` を分離結合する。[定義](./theories/allocations.v#L40) |
| `Hnodup_locs` | `NoDup locs`。1 個の割り当て位置は割り当てリストに一度だけ現れる。 |
| `Hnot_null` | `Forall (λ l, loc_a l ≠ 0) locs`。割り当て済みノードのアドレスはすべて非ヌルである。 |

全マークが `false` であることは [`collect` の追加事前条件](./src/lib.rs#L529) である。`owned_nodes3` は `marks` の内容に対応する実メモリを記述するため、探索中にも同じ述語で更新後のマークを扱える。`collect` の証明では入口で `Collector_inv_t` を展開し、マーク・スイープの補助関数には `owned_nodes3` と各関数が要求する純粋条件を渡す。結果を使って `Collector` の不変条件を再び組み立てる。[`Collector_collect_proof`](./output/gc3/proofs/proof_Collector_collect.v#L20)

## 参照する Rocq 定義

### リストの先頭・解放

- `allocation_head locs` は `locs` の先頭位置、空リストなら `NULL_loc`。`allocation_next locs i = allocation_head (drop (S i) locs)` なので、最後のノードの `alloc_next` はヌルになる。[定義](./theories/allocations.v#L6)
- `edge_head entries` は先頭の `(cell, target)` の `cell`、空リストなら `NULL_loc`。`owned_edges` の各 `cell` はアドレスが非ゼロなので、`edge_head (drop j entries)` のアドレスがゼロなら、`j ≤ length entries` のもとで `j = length entries` が従う。[定義と `edge_cursor_done`](./theories/edges.v#L5)
- `freeable_nz l len q k` は `len = 0` なら `True`、それ以外なら `freeable l len q k` である。後者は `l` の由来情報が指す割り当てについて、先頭アドレス・長さ・種類 `k` の情報と、生存状態に対する持分 `q` を持つことを表す。`gc3` のノードと出辺セルでは `q = 1`、`k = HeapAlloc` を使う。[`freeable_nz`](../../theories/refinedrust/radium/ghost_state.v#L213)・[`freeable_def`](../../theories/refinedrust/radium/ghost_state.v#L177)
- `alloc_dead l` は `l` の由来情報が示す割り当て ID に対し、状態 `false` の `alloc_alive` を全持分で持つことを表す。`dead_edges entries` は各 `(cell, target)` の `cell` について `alloc_dead cell` を分離結合する。[`alloc_dead`](../../theories/refinedrust/radium/ghost_state.v#L186)・[`dead_edges`](./theories/edges.v#L55)

`owned_node3` と `owned_edge` で格納領域に付く `guarded true` は、所有命題 `P` を `maybe_creds true ∗ ▷ P` で包む RefinedRust の定義である。[`guarded`](../../theories/refinedrust/rust_typing/base/ltype_rules.v#L1133)

### グラフ・到達可能性・マーク

- `valid_target locs l` は `l = NULL_loc ∨ l ∈ locs`。`edges_valid locs entries` は `entries` の全ペアの第2成分が `valid_target locs` を満たすことを表す。[定義](./theories/graph.v#L5)
- `graph_edge locs nexts from to` は、ある `i, ns` について `locs !! i = Some from`、`nexts !! i = Some ns`、`to ∈ (snd <$> ns)`、`to ∈ locs` が成立することを表す。したがってヌルの参照先を持つ出辺セルは格納できるが、`Collector` の不変条件下でヌルへのグラフ上の辺は生じない。[定義](./theories/graph.v#L12)
- `reachable_node locs nexts root target` は、`root ∈ locs` なら `root` 自体に到達でき、到達済みの `from` から `graph_edge` で結ばれた `to` にさらに到達できる、という帰納的な関係である。[定義](./theories/graph.v#L16)
- `all_unmarked marks` は `Forall (fun m => m = false) marks` である。`keep_marked xs marks` は `xs` と `marks` を並行して読み、対応するマークが `true` の要素を元の順に取り出す。いずれかのリストの末尾で走査を終える。`is_marked locs marks l` は `l ∈ keep_marked locs marks` を表す。`marks_closed_graph locs nexts marks` は、マーク済みノードから出る全グラフ辺の参照先もマーク済みであることを表す。[`all_unmarked`](../extra_proofs/gc/gc_defs.v#L92)・[`keep_marked`](../extra_proofs/gc/gc_defs.v#L737)・[`is_marked` と `marks_closed_graph`](./theories/graph.v#L28)

[`mark_walk locs nexts pending before after`](./theories/graph.v#L34) は、探索対象のリスト `pending` を処理した結果、マークが `before` から `after` に変わるという帰納的な関係である。4 つの構成子は次の処理に対応する。

| 構成子 | 先頭の状態 | 残りの探索に渡す対象とマーク |
| --- | --- | --- |
| `mark_walk_done` | 対象リストが空 | `after = before` |
| `mark_walk_null` | 先頭が `NULL_loc` | 残りの対象を `before` から探索する。 |
| `mark_walk_seen` | 先頭が `locs[i]` で、`before[i] = true` | 残りの対象を `before` から探索する。 |
| `mark_walk_visit` | 先頭が `locs[i]` で、`before[i] = false`。`nexts[i] = ns` | `<[i := true]> before` を使い、`ns` の参照先を残りの対象の前に置いた `(snd <$> ns) ++ pending` を探索する。ここでの `pending` は先頭を除いた残りを指す。 |

`mark_walk_app` は、最初の対象列を `before` から処理した結果が `middle`、次の対象列を `middle` から処理した結果が `after` なら、連結した対象列を `before` から処理した結果が `after` になることを示す。`mark_children` のループでは、これに対応する途中のマーク状態を `current` として持つ。[`mark_walk_app`](./theories/graph.v#L50)

### ルートの登録と候補列

- `can_change_root add count` は、`add = true` なら `count < MaxInt usize`、`add = false` なら `0 < count` を `bool_decide` で真偽値にする。`change_root_payload add payload` は、この判定が `true` の場合に限り `payload.2` を 1 増減する。`payload.1` はどの場合も保持する。[定義](./theories/root_counts.v#L7)
- `root_candidate node payload` は `payload.2 > 0` なら `node`、カウントがゼロなら `NULL_loc` を返す。`root_scan locs vals = zip_with root_candidate locs vals` は各割り当てについてこの判定を順に行ったリストで、カウントがゼロの位置にもヌル要素が残る。[定義](./theories/root_counts.v#L15)
- `positive_root locs vals root` は、`locs !! i = Some root` かつ `vals !! i = Some payload` かつ `0 < payload.2` となる `i, payload` が存在することを表す。`reachable_counted locs nexts vals target` は、ある `positive_root` から `reachable_node` で `target` に到達できることを表す。[定義](./theories/root_counts.v#L21)
- `mark_roots_rel locs nexts before roots after` は `mark_walk locs nexts roots before after` と同じ関係である。`reachable_roots locs nexts roots target` は `roots` のいずれかの要素から `reachable_node` で `target` に到達できることを表す。`NULL_loc ∉ locs` のもとで、`roots = root_scan locs vals` を使った `reachable_roots` と `reachable_counted` は同値になる。[関係の定義](./theories/roots.v#L6)・[`root_scan_reachable`](./theories/root_counts.v#L44)

### スイープの結果と処理途中の状態

- `retained xs marks = reverse (keep_marked xs marks)`。マーク済みの要素を拾い、順序を反転する。`retained_prefix i xs marks = retained (take i xs) (take i marks)` は先頭 `i` 件について同じ処理をする。[定義](./theories/sweep_list.v#L7)
- `keep_unmarked xs marks = keep_marked xs (negb <$> marks)`。マークを反転してから選択するので、元のマークが `false` の位置を拾う。`sweep_freed cut locs marks` は、両リストから先頭 `cut` 件を除いた範囲で、`keep_unmarked` が選ぶ各 `l` について `alloc_dead l` を分離結合する。`gc3` の呼び出しは `cut = 0` を使う。[定義](../extra_proofs/gc/sweep_contract.v#L13)
- `swept_edges nexts marks` は、`keep_unmarked nexts marks` が選ぶ各出辺列 `chain` について `dead_edges chain` を分離結合する。よって解放されたノードが所有していた出辺セルの解放状態も表せる。[定義](./theories/sweep_list.v#L115)
- `sweep_partition π Node_sls Edge_sls i vals locs nexts marks` は、各リストの `drop i` に対する未処理ノードの `owned_nodes3` と、処理済み接頭辞を表す `sweep_progress` の分離結合である。後者は `retained_prefix` で選んだ生存ノードを全マーク `false` の状態で所有し、接頭辞についての `sweep_freed 0` と `swept_edges` も持つ。[定義](./theories/sweep_list.v#L131)

## 関数仕様

以降、`Collector_inv_t (vals, locs, nexts, marks)` を持つとは、`Collector` の格納領域と対応する不変条件を持つことをいう。`#[rr::raw_mut_self]` が付くメソッドは、引数 `collector` を [`alias_ref_t`](../../theories/refinedrust/rust_typing/primitive/alias_ptr.v#L204) で受け取り、`Collector_inv_t` の所有権を `#type` の前後条件で明示する。`Collector::alloc` は通常の可変参照で受け取り、`h.cur` をもとに更新した状態を `#[rr::observe("h.ghost" : ...)]` で指定する。

### 確保・解放とフィールド操作

#### `dealloc_storage<T>`

[実装と仕様](./src/lib.rs#L40)

- **動作**　`T` のレイアウトを使って `std::alloc::dealloc` で格納領域を解放する。コンパイル時のアサーションにより、`std::mem::needs_drop::<T>()` が `false` の型で使用する。検証時は同じ型のサイズとアラインメントを使う Radium の `Free` 命令に対応づける。[`dealloc_storage_def`](../extra_proofs/gc/deallocation.v#L4)
- **事前条件**　`0 < ly_size {ly_of T}`。`ptr` に型 `T` の論理値 `b` を持つ格納領域を所有し、`freeable_nz ptr (ly_size {ly_of T}) 1 HeapAlloc` を持つ。サイズが正なので、`freeable_nz` を展開するとこの割り当ての全解放権が必要になる。
- **事後条件**　`()` を返し、`alloc_dead ptr` を得る。`ptr` の由来情報が示す割り当ては解放済みである。

#### `Node::link_survivor`

[実装と仕様](./src/lib.rs#L53)

- **動作**　生存ノードの `marked` を `false` に戻し、`alloc_next` を生存リストの先頭 `kept` に付け替える。
- **事前条件**　`node` にフィールド順 `(v.1, edges, true, v.2, link)` の `Node_ty` の格納領域を所有する。
- **事後条件**　`()` を返し、`node` に `(v.1, edges, false, v.2, kept)` の格納領域を所有する。値、出辺の先頭、ルート数を保存する。

#### `Node::scan_allocation`

[実装と仕様](./src/lib.rs#L66)

- **動作**　1 個のノードからマーク、割り当てリストの次ポインタ、出辺リストの先頭を読む。
- **事前条件**　`node` に `(v.1, edges, mark, v.2, link)` の `Node_ty` の格納領域を所有する。
- **事後条件**　同じフィールド値を持つ格納領域を返し、戻り値は `(mark, link, edges)` である。

#### `Node::discover`

[実装と仕様](./src/lib.rs#L75)

- **動作**　ノードの旧マークを読み、`marked` を `true` に設定する。旧マークと出辺リストの先頭を返す。
- **事前条件**　`node` に `(v.1, edges, old, v.2, link)` の `Node_ty` の格納領域を所有する。
- **事後条件**　`node` に `(v.1, edges, true, v.2, link)` の格納領域を所有し、戻り値は `(old, edges)` である。

#### `Edge::read`

[実装と仕様](./src/lib.rs#L89)

- **動作**　1 個の出辺セルから参照先とリストの次ポインタを読む。
- **事前条件**　`cell` に `(target, next)` の `Edge_ty` の格納領域を所有する。
- **事後条件**　同じフィールド値を持つ格納領域を返し、戻り値は `(target, next)` である。

#### `make_edge`

[実装と仕様](./src/lib.rs#L100)

- **動作**　`Edge { target, next }` を `Box` で確保し、生ポインタに変換して返す。
- **事前条件**　`target` と `next` を生ポインタとして受け取る。ヒープ所属などの追加条件はない。
- **事後条件**　ある非ヌルの `cell` を返す。`cell` の `Edge_ty` のフィールドは `(target, next)` であり、この格納領域の所有権と `freeable_nz cell (ly_size (use_layout_alg' Edge_sls)) 1 HeapAlloc` を得る。これらが `owned_edge` を構成する。

#### `drop_edges`

[実装と仕様](./src/lib.rs#L111)

- **動作**　出辺セルの `next` を読んでからそのセルを解放し、次へ進む。参照先の `Node` の所有権や解放権は消費しない。
- **事前条件**　`cursor = edge_head chain`。`owned_edges π Edge_sls chain` により、各セルの格納領域と解放権を所有する。
- **事後条件**　`()` を返し、`dead_edges chain` を得る。これは `chain` に含まれるすべての `cell` が解放済みであることを表す。
- **ループ不変条件**　ある `i ≤ length chain` について `cursor = edge_head (drop i chain)`。未処理の `drop i chain` は `owned_edges` で所有し、処理済みの `take i chain` は `dead_edges` で表す。

#### `make_node`

[実装と仕様](./src/lib.rs#L148)

- **動作**　値 `v`、空の出辺列、`false` のマーク、ルート数 `0`、次の割り当て `link` を持つ `Node` を `Box` で確保し、生ポインタに変換して返す。
- **事前条件**　`MinInt i32 ≤ v ≤ MaxInt i32`。`link` は生ポインタ引数として受け取る。[整数型の上下限](../../theories/refinedrust/radium/int_type.v#L103)
- **事後条件**　ある `l` を返す。`l` の `Node_ty` のフィールドは `(v, NULL_loc, false, 0, link)` であり、この格納領域の所有権と `freeable_nz l (ly_size (use_layout_alg' Node_sls)) 1 HeapAlloc` を得る。`loc_a l ≠ 0` かつ `MinInt usize ≤ loc_a l ≤ MaxInt usize` が成立する。

### `Collector` の構築・出辺の更新

#### `Collector::new`

[実装と仕様](./src/lib.rs#L170)

- **動作**　`head` をヌルにした空の割り当てリストを持つ `Collector` を作る。
- **事前条件**　引数と追加事前条件はない。
- **事後条件**　論理状態 `([], [], [], [])` の `Collector` を返す。`allocation_head [] = NULL_loc` であり、空のノード列について `Collector` の不変条件が成立する。

#### `Collector::alloc`

[実装と仕様](./src/lib.rs#L178)

- **動作**　旧 `head` を `alloc_next` に持つノードを確保し、新しい `head` にする。
- **事前条件**　不変条件を満たす `Collector` を `&mut self` で受け取り、`MinInt i32 ≤ v ≤ MaxInt i32` を満たす値を受け取る。
- **事後条件**　非ヌルの新規ノード `ptr` を返す。`h.cur = (vals, locs, nexts, marks)` に対する更新を `h.ghost` に `(((v, 0) :: vals), ptr :: locs, [] :: nexts, false :: marks)` として記録する。新規ノードのルート数は `0` なので、外部ルートへの登録は `try_add_root` で行う。

#### `Collector::add_next`

[実装と仕様](./src/lib.rs#L195)

- **動作**　`target` を指す出辺セルを 1 個確保し、`node` の出辺リストの先頭に挿入する。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`nexts !! i = Some old` が成立する。`valid_target locs target`、つまり `target = NULL_loc` または `target ∈ locs` が必要である。
- **事後条件**　`()` を返し、ある新規セル `cell` について `nexts` を `<[i := (cell, target) :: old]> nexts` に更新した `Collector_inv_t` を得る。他の 3 リストは同じで、新しいセルは更新後の `owned_edges` に含まれる。

#### `Collector::clear_nexts`

[実装と仕様](./src/lib.rs#L216)

- **動作**　`node.edges` をヌルにし、保存しておいた旧出辺リストの全セルを `drop_edges` で解放する。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`nexts !! i = Some old` が成立する。
- **事後条件**　`()` を返し、`nexts` を `<[i := []]> nexts` に更新した `Collector_inv_t` と `dead_edges old` を得る。`old` の全セルの割り当てが解放済みになる。`vals`、`locs`、`marks` は保存される。

#### `Collector::set_nexts`

[実装と仕様](./src/lib.rs#L240)

- **動作**　`clear_nexts` で旧出辺を解放し、`right_target`、`left_target` の順に先頭挿入する。結果のリスト順は左、右となる。ヌルの参照先についても 1 個のセルを確保し、マーク時にはヌルを読み飛ばす。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`nexts !! i = Some old` が成立する。`left_target` と `right_target` のそれぞれが `valid_target locs` を満たす。
- **事後条件**　`()` を返し、ある `first, second` について `nexts` を `<[i := [(first, left_target); (second, right_target)]]> nexts` に更新した `Collector_inv_t` を得る。`dead_edges old` が旧セルの解放を表す。`vals`、`locs`、`marks` は保存される。

### ルート数の更新

#### `Collector::try_add_root`

[実装と仕様](./src/lib.rs#L272)

- **動作**　`change_root(node, true)` を呼び出して、外部ルートの登録を 1 件追加する。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`vals !! i = Some payload` が成立する。
- **事後条件**　戻り値は `can_change_root true payload.2`。`payload.2 < MaxInt usize` なら `true` を返してカウントを 1 増やし、上限なら `false` を返してカウントを保存する。`Collector_inv_t` の `vals` は `<[i := change_root_payload true payload]> vals` になり、他の 3 リストは保存される。

#### `Collector::try_remove_root`

[実装と仕様](./src/lib.rs#L292)

- **動作**　`change_root(node, false)` を呼び出して、外部ルートの登録を 1 件取り消す。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`vals !! i = Some payload` が成立する。
- **事後条件**　戻り値は `can_change_root false payload.2`。`0 < payload.2` なら `true` を返してカウントを 1 減らし、ゼロなら `false` を返してカウントを保存する。`Collector_inv_t` の `vals` は `<[i := change_root_payload false payload]> vals` になり、他の 3 リストは保存される。ノードの解放は `collect` で行う。

#### `Collector::change_root`

[実装と仕様](./src/lib.rs#L312)

- **動作**　`add` が `true` なら `usize::MAX` を、`false` なら `0` を境界とする。境界に達していれば `false` を返す。増減可能なら `root_count` を更新して `true` を返す。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`locs !! i = Some node`、`vals !! i = Some payload` が成立する。`add` は更新方向を表す真偽値である。
- **事後条件**　戻り値は `can_change_root add payload.2`。`vals` を `<[i := change_root_payload add payload]> vals` に更新した `Collector_inv_t` を返す。`change_root_payload` の定義により、成功時にだけ `payload.2` が 1 増減する。`payload.1`、`locs`、`nexts`、`marks` を保存する。

### マーク処理

#### `Collector::discover`

[実装と仕様](./src/lib.rs#L339)

- **動作**　`Node::discover` を呼び、ヒープ内の 1 ノードをマークする。
- **事前条件**　`locs !! i = Some node`。`length locs = length vals`、`length marks = length vals` と、更新前の `owned_nodes3 π Node_sls Edge_sls vals locs nexts marks` を持つ。この述語から添字 `i` のノードとその出辺リストの所有権を取り出せる。
- **事後条件**　ある `old, chain` について、`marks !! i = Some old`、`nexts !! i = Some chain`、`Forall (λ e, loc_a e.1 ≠ 0) chain` が成立する。`(old, edge_head chain)` を返し、`marks` を `<[i := true]> marks` に更新した `owned_nodes3` を得る。`edge_head` により `chain` が空なら第2戻り値はヌルになる。

#### `Collector::read_edge`

[実装と仕様](./src/lib.rs#L356)

- **動作**　`Edge::read` を呼び、あるノードの出辺リスト中の 1 セルを読む。
- **事前条件**　`i < length vals`、`nexts !! i = Some chain`、`chain !! j = Some (cursor, target)` と、全ノードの `owned_nodes3` を持つ。`owned_nodes3` の添字 `i` に含まれる `owned_edges` が `cursor` のセルの保持を保証する。
- **事後条件**　同じ `owned_nodes3` を返す。戻り値は `(target, edge_head (drop (S j) chain))` であり、`owned_edges` の定義に従って次のセルを指す。末尾なら第2戻り値はヌルである。

#### `Collector::mark_from`

[実装と仕様](./src/lib.rs#L370)

- **動作**　`root` がヌルなら直ちに返る。ノードであれば `discover` で自分をマークする。旧マークが `true` ならそこで返り、`false` なら `mark_children` で出辺を順に深さ優先で探索する。
- **事前条件**　`valid_target locs root`。`length locs = length vals`、`length marks = length vals`、`Forall (edges_valid locs) nexts`、`Forall (λ l, loc_a l ≠ 0) locs` と、更新前の `owned_nodes3` を持つ。すでにマーク済みのノードがある状態からも呼び出せる。
- **事後条件**　`()` を返し、ある `after` について `mark_walk locs nexts [root] marks after` と `length after = length vals` が成立する。`after` を使った `owned_nodes3` を得る。ヌルと既訪問の場合は `mark_walk_null` と `mark_walk_seen` によりマークが保存される。初訪問の場合は `mark_walk_visit` により、`root` の位置を先に `true` にした状態で出辺列の探索を始める。合流や循環で同じノードに再び到達すると、更新済みのマークを読んで出辺の再探索を省く。

#### `Collector::mark_children`

[実装と仕様](./src/lib.rs#L395)

- **動作**　`read_edge` で各セルの `target` と `next` を読み、`mark_from(target)` を実行してから `next` へ進む。
- **事前条件**　`i < length vals`、`nexts !! i = Some chain`、`cursor = edge_head chain`、`Forall (λ e, loc_a e.1 ≠ 0) chain`。さらに `length locs = length vals`、`length marks = length vals`、`Forall (edges_valid locs) nexts`、`Forall (λ l, loc_a l ≠ 0) locs`、更新前の `owned_nodes3` を持つ。
- **事後条件**　`()` を返し、ある `after` について `mark_walk locs nexts (snd <$> chain) marks after` と `length after = length vals` が成立する。`after` を使った `owned_nodes3` を得る。`snd <$> chain` は出辺セルに格納された参照先を、ヌルも含めてリスト順に並べたものである。
- **ループ不変条件**　ある `j ≤ length chain` について `cursor = edge_head (drop j chain)`。処理済みの `j` 件について `mark_walk locs nexts (snd <$> take j chain) marks current` が成立し、`length current = length vals` と `current` に対応する `owned_nodes3` を持つ。次の `mark_from` はこの `current` を入力として呼ばれるため、前の出辺の探索で設定したマークを引き継ぐ。[`mark_edge_take_step`](./theories/graph.v#L62)

#### `Collector::root_candidate`

[実装と仕様](./src/lib.rs#L429)

- **動作**　`node.root_count` が正なら `node`、ゼロならヌルを第1成分に選ぶ。`node.alloc_next` を第2成分に返す。
- **事前条件**　`locs !! i = Some node`、`vals !! i = Some payload`、`length locs = length vals` と、全ノードの `owned_nodes3` を持つ。
- **事後条件**　同じ `owned_nodes3` を返す。戻り値は `(root_candidate node payload, allocation_next locs i)` である。前者は `payload.2` が正かを判定した結果で、後者は `drop (S i) locs` の先頭、末尾ならヌルである。

#### `Collector::mark_roots`

[実装と仕様](./src/lib.rs#L447)

- **動作**　割り当てリストを先頭から走査する。各ノードの `root_candidate` を求め、その結果を `mark_from` に渡す。ルート数がゼロのときはヌルを渡すので、その回のマーク状態は変わらない。
- **事前条件**　`cursor = allocation_head locs`。`length locs = length vals`、`length marks = length vals`、`Forall (edges_valid locs) nexts`、`Forall (λ l, loc_a l ≠ 0) locs` と、更新前の `owned_nodes3` を持つ。
- **事後条件**　`()` を返し、ある `after` について `mark_roots_rel locs nexts marks (root_scan locs vals) after` と `length after = length vals` が成立する。`after` を使った `owned_nodes3` を得る。関係を展開すると、`root_scan locs vals` が列挙した候補を `marks` から順に処理する `mark_walk` になる。
- **ループ不変条件**　ある `i ≤ length locs` について `cursor = allocation_head (drop i locs)`。`take i (root_scan locs vals)` を処理した結果が `current` であることを `mark_roots_rel` で記述する。`length current = length vals` と `current` に対応する `owned_nodes3` を持ち、次のルート候補をその状態から探索する。[`mark_roots_take_step`](./theories/roots.v#L11)

### スイープと GC 全体

#### `Collector::sweep`

[実装と仕様](./src/lib.rs#L478)

- **動作**　割り当てリストを走査する。マーク済みノードはマークを `false` に戻して生存リストの先頭 `kept` に挿入する。未マークのノードは、出辺セルを `drop_edges` で解放してからノード自体を `dealloc_storage` で解放する。次の割り当てへのポインタは各ノードを処理する前に取得する。
- **事前条件**　`cursor = allocation_head locs`。`locs`、`nexts`、`marks` の長さは `vals` と等しく、`Forall (λ l, loc_a l ≠ 0) locs` と元の `owned_nodes3` を持つ。個々の処理は入力のマークで決まる。
- **事後条件**　`alive := retained locs marks` とすると、`allocation_head alive` を返す。`owned_nodes3 π Node_sls Edge_sls (retained vals marks) alive (retained nexts marks) (replicate (length alive) false)` を得る。`retained` はマーク済みノードを選んで逆順に並べるので、生存リストへの先頭挿入と合致する。さらに `sweep_freed 0 locs marks ∗ swept_edges nexts marks` により、未マークだったノード本体とその全出辺セルの解放を保証する。
- **ループ不変条件**　ある `i ≤ length locs` について `cursor = allocation_head (drop i locs)`、`kept = allocation_head (retained_prefix i locs marks)`。`sweep_partition` により、未処理の接尾辞の所有権、処理済み接頭辞の生存リストの所有権、処理済み接頭辞から解放したノードおよび出辺セルの解放状態を同時に持つ。

#### `Collector::collect`

[実装と仕様](./src/lib.rs#L519)

- **動作**　`mark_roots(self.head)` でルートからマークし、`self.head` を `sweep(self.head)` が返す生存リストの先頭に更新する。
- **事前条件**　`Collector_inv_t (vals, locs, nexts, marks)` を持ち、`all_unmarked marks`、つまり全ノードの初期マークが `false` である。Rust の安全性条件として、呼び出し後は回収されたノードを指すポインタを使用しない。
- **事後条件**　`()` を返す。元のノードリストと同じ長さのマーク列 `marked` が存在し、`alive := retained locs marked` とすると次が成立する。
  1. `Collector` の論理状態は `(retained vals marked, alive, retained nexts marked, replicate (length alive) false)` である。生存ノードの値、ルート数、出辺列を保持し、全マークを `false` に戻す。
  2. 任意の `l` について、`reachable_counted locs nexts vals l ↔ l ∈ alive`。元のヒープで正のルート数を持つノードのいずれかから到達できることと、`l` が生存リストに載ることが同値である。
  3. 任意の `l` について、`reachable_counted alive (retained nexts marked) (retained vals marked) l ↔ reachable_counted locs nexts vals l`。スイープ後のヒープ上でも同じ到達可能性を持つ。
  4. `sweep_freed 0 locs marked ∗ swept_edges nexts marked`。生存リストに残らなかったノード本体と、それぞれの出辺セルが解放済みである。

証明では、`mark_roots_exact` に `NoDup locs`、`NULL_loc ∉ locs`、`all_unmarked marks`、`mark_roots_rel` を渡す。これにより、マークされた集合がルート候補列から到達できる集合と一致し、かつマーク済みノードの出辺先もマーク済みであると分かる。`root_scan_reachable` で候補列からの到達可能性を `reachable_counted` に置き換える。これらを使い、`retained_edges_valid` で生存ノードの非ヌルの出辺先が生存リストに含まれることを示し、`retained_reachability` で回収前後の到達可能性を対応づける。[`mark_roots_exact`](./theories/roots.v#L22)・[`root_scan_reachable`](./theories/root_counts.v#L44)・[`retained_edges_valid`](./theories/sweep_list.v#L99)・[`retained_reachability`](./theories/sweep_list.v#L64)・[証明での使用箇所](./output/gc3/proofs/proof_Collector_collect.v#L37)

## Rust のテスト関数

次の 3 関数は `#[cfg(test)]` 内にあり、`rr` の前後条件は付いていない。ここでは実行時に確認する内容を記す。

- `assert_allocations` は `collector.head` から割り当てリストをたどり、`expected` と同じ順序、各ノードの未マーク状態、リスト末尾のヌルを確認する。[実装](./src/lib.rs#L558)
- `rejects_counter_boundaries_without_changing_the_count` は、ルート数ゼロでの減算と `usize::MAX` での加算が失敗して値を保存すること、および上限からの減算が成功することを確認する。[実装](./src/lib.rs#L572)
- `collects_the_union_of_reachable_nodes_from_multiple_roots` は、合流、循環、重複する参照先、ヌルを含む複数ルートのグラフで生存リストを確認する。ルートの登録解除と出辺の置き換え後に再収集し、最後のルートを解除するとリストが空になることも確認する。[実装](./src/lib.rs#L590)
