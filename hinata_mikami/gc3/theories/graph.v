From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs sweep_contract.

Definition valid_target (locs : list loc) (l : loc) : Prop :=
  l = NULL_loc ∨ l ∈ locs.

Definition edge_entry := (loc * loc)%type.
Definition edges_valid (locs : list loc) (entries : list edge_entry) : Prop :=
  Forall (λ e, valid_target locs e.2) entries.

Definition graph_edge (locs : list loc) (nexts : list (list edge_entry)) (from to : loc) : Prop :=
  ∃ i ns, locs !! i = Some from ∧ nexts !! i = Some ns ∧
    to ∈ (snd <$> ns) ∧ to ∈ locs.

Inductive reachable_node (locs : list loc) (nexts : list (list edge_entry)) (root : loc) : loc → Prop :=
| reachable_node_root : root ∈ locs → reachable_node locs nexts root root
| reachable_node_step from to :
    reachable_node locs nexts root from →
    graph_edge locs nexts from to →
    reachable_node locs nexts root to.

Lemma reachable_node_trans locs nexts root mid target :
  reachable_node locs nexts root mid → reachable_node locs nexts mid target →
  reachable_node locs nexts root target.
Proof. intros Hmid Htarget. induction Htarget; eauto using reachable_node_step. Qed.

Definition is_marked (locs : list loc) (marks : list bool) (l : loc) : Prop :=
  l ∈ keep_marked locs marks.

Definition marks_closed_graph locs nexts marks :=
  ∀ from to, is_marked locs marks from → graph_edge locs nexts from to → is_marked locs marks to.

Inductive mark_walk (locs : list loc) (nexts : list (list edge_entry)) :
    list loc → list bool → list bool → Prop :=
| mark_walk_done marks : mark_walk locs nexts [] marks marks
| mark_walk_null pending before after :
    mark_walk locs nexts pending before after →
    mark_walk locs nexts (NULL_loc :: pending) before after
| mark_walk_seen node i pending before after :
    locs !! i = Some node → before !! i = Some true →
    mark_walk locs nexts pending before after →
    mark_walk locs nexts (node :: pending) before after
| mark_walk_visit node i ns pending before after :
    locs !! i = Some node → before !! i = Some false →
    nexts !! i = Some ns →
    mark_walk locs nexts ((snd <$> ns) ++ pending) (<[i := true]> before) after →
    mark_walk locs nexts (node :: pending) before after.

Lemma mark_walk_app locs nexts left right before middle after :
  mark_walk locs nexts left before middle →
  mark_walk locs nexts right middle after →
  mark_walk locs nexts (left ++ right) before after.
Proof.
  intros Hleft. induction Hleft; simpl; intro Hright; first done.
  - by constructor; apply IHHleft.
  - eapply mark_walk_seen; eauto.
  - eapply mark_walk_visit; try eassumption.
    rewrite assoc. by apply IHHleft.
Qed.

Lemma mark_edge_take_step locs nexts (chain : list edge_entry) i cell target before middle after :
  chain !! i = Some (cell, target) →
  mark_walk locs nexts (snd <$> take i chain) before middle →
  mark_walk locs nexts [target] middle after →
  mark_walk locs nexts (snd <$> take (S i) chain) before after.
Proof.
  intros Hentry Hprefix Hmark.
  rewrite (take_S_r _ _ _ Hentry) fmap_app /=.
  eauto using mark_walk_app.
Qed.

Lemma is_marked_lookup locs marks i node :
  locs !! i = Some node → marks !! i = Some true → is_marked locs marks node.
Proof. intros. apply elem_of_keep_marked. eauto. Qed.

Lemma is_marked_insert locs marks i node l :
  locs !! i = Some node → (i < length marks)%nat →
  is_marked locs (<[i := true]> marks) l ↔ l = node ∨ is_marked locs marks l.
Proof.
  intros Hnode Hbound. unfold is_marked. rewrite !elem_of_keep_marked.
  split.
  - intros (j & Hl & Hmark). destruct (decide (j = i)) as [->|Hne].
    + left. congruence.
    + rewrite list_lookup_insert_ne in Hmark; last congruence. eauto.
  - intros [->|(j & Hl & Hmark)].
    + exists i. rewrite list_lookup_insert_eq; last done. done.
    + exists j. split; first done.
      destruct (decide (j = i)) as [->|Hne].
      * by rewrite list_lookup_insert_eq.
      * by rewrite list_lookup_insert_ne.
Qed.

Lemma valid_target_member locs l :
  valid_target locs l → loc_a l ≠ 0 → l ∈ locs.
Proof.
  intros [->|Hmember] Hnonnull; last done.
  exfalso. apply Hnonnull. reflexivity.
Qed.

Lemma valid_target_null locs l :
  Forall (λ a, loc_a a ≠ 0) locs → valid_target locs l → loc_a l = 0 → l = NULL_loc.
Proof. rewrite Forall_forall. intros Hnonnull [->|Hmem] Hz; [done|naive_solver]. Qed.

Lemma no_null_member (locs : list loc) :
  Forall (λ l, loc_a l ≠ 0) locs → NULL_loc ∉ locs.
Proof. rewrite Forall_forall. intros Hnon Hin. apply (Hnon _ Hin). reflexivity. Qed.

Lemma all_unmarked_not_marked locs marks l :
  all_unmarked marks → ¬ is_marked locs marks l.
Proof.
  unfold all_unmarked, is_marked. rewrite Forall_lookup elem_of_keep_marked.
  intros Hunmarked (i & _ & Hmark). specialize (Hunmarked _ _ Hmark). discriminate.
Qed.

Lemma target_from_edge_lookup locs nexts i chain j cell target :
  Forall (edges_valid locs) nexts → nexts !! i = Some chain →
  chain !! j = Some (cell, target) → valid_target locs target.
Proof. rewrite Forall_lookup. intros H Hchain. specialize (H _ _ Hchain).
  unfold edges_valid in H. rewrite Forall_lookup in H. intro He. exact (H j (cell, target) He).
Qed.

Lemma reachable_node_source locs nexts root target :
  reachable_node locs nexts root target → root ∈ locs.
Proof. induction 1; done. Qed.

Definition frontier_closed locs nexts (pending : list loc) marks :=
  ∀ from to, is_marked locs marks from → graph_edge locs nexts from to →
    is_marked locs marks to ∨ to ∈ pending.

Definition live_from locs nexts (seeds : loc → Prop) target :=
  ∃ root, seeds root ∧ reachable_node locs nexts root target.

Definition live_during locs nexts (pending : list loc) marks :=
  live_from locs nexts (λ root, is_marked locs marks root ∨ root ∈ pending).

Lemma live_from_mono locs nexts (seeds other : loc → Prop) target :
  (∀ root, seeds root → root ∈ locs → live_from locs nexts other root) →
  live_from locs nexts seeds target → live_from locs nexts other target.
Proof.
  intros Hmap (root & Hseed & Hpath).
  destruct (Hmap root Hseed (reachable_node_source _ _ _ _ Hpath)) as (r & Hr & Hreach).
  exists r. eauto using reachable_node_trans.
Qed.

Lemma live_during_cons locs nexts pending marks node target :
  (node ∉ locs ∨ is_marked locs marks node) →
  live_during locs nexts (node :: pending) marks target ↔
  live_during locs nexts pending marks target.
Proof.
  intros Hnode. split; apply live_from_mono; intros root Hseed Hmem;
    exists root; split; try by constructor.
  - destruct Hseed as [Hm|Hin]; first by left.
    apply elem_of_cons in Hin as [->|Hin]; [intuition|by right].
  - set_solver.
Qed.

Lemma live_during_visit locs nexts pending marks i node ns target :
  NoDup locs → locs !! i = Some node → nexts !! i = Some ns →
  (i < length marks)%nat →
  live_during locs nexts (node :: pending) marks target ↔
  live_during locs nexts ((snd <$> ns) ++ pending) (<[i := true]> marks) target.
Proof.
  intros Hunique Hloc Hnext Hbound. split; apply live_from_mono; intros root Hseed Hmem.
  - exists root. split; last by constructor.
    destruct Hseed as [Hm|Hin].
    + left. apply (is_marked_insert _ _ i node); eauto.
    + apply elem_of_cons in Hin as [->|Hin].
      * left. apply (is_marked_insert _ _ i node); eauto.
      * right. apply elem_of_app. by right.
  - destruct Hseed as [Hm|Hin].
    + apply (is_marked_insert _ _ i node) in Hm; try assumption.
      exists root. split; last by constructor. set_solver.
    + apply elem_of_app in Hin as [Hchild|Hin].
      * exists node. split; first by right; left.
        eapply reachable_node_step; [constructor|exists i, ns]; eauto using list_elem_of_lookup_2.
      * exists root. split; [right; set_solver|by constructor].
Qed.

Lemma mark_walk_exact locs nexts pending before after :
  NoDup locs → NULL_loc ∉ locs →
  mark_walk locs nexts pending before after →
  frontier_closed locs nexts pending before →
  marks_closed_graph locs nexts after ∧
  (∀ l, live_during locs nexts pending before l ↔ is_marked locs after l).
Proof.
  intros Hunique Hnonnull Hwalk.
  induction Hwalk as [marks|pending before after Hwalk IH|
    node i pending before after Hl Hm Hwalk IH|
    node i ns pending before after Hl Hm Hns Hwalk IH]; intros Hclosed.
  - have Hfinal : marks_closed_graph locs nexts marks.
    { intros from to Hfrom Hedge. specialize (Hclosed _ _ Hfrom Hedge). set_solver. }
    split; first done. intros l. split.
    + intros (root & [Hmark|Hnil] & Hreach); last set_solver.
      induction Hreach; eauto.
    + intros Hmark. exists l. split; first by left.
      constructor. apply elem_of_keep_marked in Hmark as (i & Hi & _).
      eauto using list_elem_of_lookup_2.
  - destruct IH as [Hfinal Hexact].
    { intros from to Hfrom Hedge. specialize (Hclosed _ _ Hfrom Hedge).
      unfold graph_edge in Hedge. destruct Hedge as (? & ? & ? & ? & ? & Hto).
      destruct Hclosed as [Htarget_mark|[->|Hin]%elem_of_cons].
      - by left.
      - contradiction.
      - by right. }
    split; first done. intros l.
    rewrite live_during_cons; [apply Hexact|auto].
  - have Hseen : is_marked locs before node by eauto using is_marked_lookup.
    destruct IH as [Hfinal Hexact].
    { intros from to Hfrom Hedge. specialize (Hclosed _ _ Hfrom Hedge).
      destruct Hclosed as [Htarget_mark|[->|Hin]%elem_of_cons]; auto. }
    split; first done. intros l.
    rewrite live_during_cons; [apply Hexact|auto].
  - have Hbound := lookup_lt_Some _ _ _ Hm.
    have Hinsert u := is_marked_insert locs before i node u Hl Hbound.
    destruct IH as [Hfinal Hexact].
    {
      intros from to Hfrom Hedge. apply Hinsert in Hfrom as [->|Hold].
      - destruct Hedge as (j & es & Hj & Hes & Htarget & _).
        have Hji : j = i by eauto using NoDup_lookup. subst j.
        have Hes_eq : es = ns by congruence. subst es.
        right. apply elem_of_app. by left.
      - specialize (Hclosed _ _ Hold Hedge).
        rewrite Hinsert. set_solver.
    }
    split; first done. intros l.
    rewrite (live_during_visit _ _ _ _ _ _ _ l Hunique Hl Hns Hbound).
    apply Hexact.
Qed.

Lemma marks_closed_graph_keep_valid locs nexts marks :
  length locs = length nexts →
  Forall (edges_valid locs) nexts →
  marks_closed_graph locs nexts marks →
  Forall (edges_valid (keep_marked locs marks)) (keep_marked nexts marks).
Proof.
  intros Hlen Hvalid Hclosed. apply Forall_forall.
  intros ns (i & Hnext & Hmark)%elem_of_keep_marked.
  apply Forall_forall. intros [cell tgt] Hin.
  unfold edges_valid in Hvalid. rewrite Forall_lookup in Hvalid.
  specialize (Hvalid _ _ Hnext).
  have Htgt : valid_target locs tgt := proj1 (Forall_forall _ _) Hvalid (cell, tgt) Hin.
  destruct Htgt as [Hz|Htgt]; first by left.
  right. destruct (locs !! i) as [from|] eqn:Hfrom.
  - apply (Hclosed from tgt); first eauto using is_marked_lookup.
    exists i, ns. repeat split; try done.
    exact (list_elem_of_fmap_2 snd ns (cell, tgt) Hin).
  - exfalso. apply lookup_ge_None in Hfrom. apply lookup_lt_Some in Hnext. lia.
Qed.
