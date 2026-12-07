From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs heap_lemmas sweep_contract.
From hinata_mikami.gc3.theories Require Import graph.
From hinata_mikami.gc3.theories Require Import allocations root_counts edges.

Definition retained {A} (xs : list A) (marks : list bool) : list A :=
  reverse (keep_marked xs marks).

Definition retained_prefix {A} (i : nat) (xs : list A) (marks : list bool) : list A :=
  retained (take i xs) (take i marks).

Lemma keep_marked_app {A} (xs ys : list A) ms ns :
  length xs = length ms →
  keep_marked (xs ++ ys) (ms ++ ns) = keep_marked xs ms ++ keep_marked ys ns.
Proof.
  revert ms. induction xs as [|x xs IH]; intros [|m ms] Hlen; simpl in *; try done.
  destruct m; simpl; rewrite IH; [done|lia|done|lia].
Qed.

Lemma retained_prefix_step {A} i (xs : list A) marks x (m : bool) :
  xs !! i = Some x → marks !! i = Some m →
  retained_prefix (S i) xs marks =
    if m then x :: retained_prefix i xs marks else retained_prefix i xs marks.
Proof.
  intros Hx Hm. rewrite /retained_prefix /retained (take_S_r _ _ _ Hx) (take_S_r _ _ _ Hm).
  rewrite keep_marked_app; last (rewrite !length_take; apply lookup_lt_Some in Hx, Hm; lia).
  destruct m; simpl; [by rewrite reverse_snoc|by rewrite app_nil_r].
Qed.

Lemma lookup_reverse_pair {A B} (xs : list A) (ys : list B) i x y :
  length xs = length ys →
  reverse xs !! i = Some x → reverse ys !! i = Some y →
  ∃ j, xs !! j = Some x ∧ ys !! j = Some y.
Proof.
  intros Hlen [Hx _]%reverse_lookup_Some [Hy _]%reverse_lookup_Some.
  rewrite -Hlen in Hy. eauto.
Qed.

Lemma reachable_reverse_to locs nexts root target :
  length locs = length nexts →
  reachable_node (reverse locs) (reverse nexts) root target →
  reachable_node locs nexts root target.
Proof.
  intros Hlen Hreach. induction Hreach as [Hr|from to _ IH (i & ns & Hloc & Hns & Htarget & Hmem)].
  - constructor. exact (proj1 (elem_of_reverse _ _) Hr).
  - apply (reachable_node_step _ _ _ from); first done.
    destruct (lookup_reverse_pair _ _ _ _ _ Hlen Hloc Hns) as (j & Hj & Hjn).
    have Hmember := proj1 (elem_of_reverse _ _) Hmem. exists j, ns. done.
Qed.

Lemma reachable_counted_reverse_to locs nexts vals target :
  length locs = length vals → length locs = length nexts →
  reachable_counted (reverse locs) (reverse nexts) (reverse vals) target →
  reachable_counted locs nexts vals target.
Proof.
  intros Hvals Hnext (root & (i & v & Hl & Hv & Hpos) & Hreach).
  destruct (lookup_reverse_pair _ _ _ _ _ Hvals Hl Hv) as (j & Hj & Hjv).
  exists root. split.
  - exists j, v. done.
  - by apply reachable_reverse_to.
Qed.

Lemma retained_reachability locs nexts vals marks :
  length locs = length vals → length locs = length nexts → NoDup locs →
  (∀ l, reachable_counted locs nexts vals l ↔ is_marked locs marks l) →
  ∀ l, reachable_counted (retained locs marks) (retained nexts marks) (retained vals marks) l ↔
    reachable_counted locs nexts vals l.
Proof.
  intros Hvals Hnext Hunique Hexact l.
  rewrite -(filtered_counted_reachability _ _ _ _ Hunique Hexact l).
  pose proof (keep_marked_length_same_mask locs vals marks Hvals) as Hfiltered_vals.
  pose proof (keep_marked_length_same_mask locs nexts marks Hnext) as Hfiltered_nexts.
  unfold retained. split; first by apply reachable_counted_reverse_to.
  intros Hreach.
  apply (reachable_counted_reverse_to (reverse (keep_marked locs marks))
    (reverse (keep_marked nexts marks)) (reverse (keep_marked vals marks)));
    rewrite ?length_reverse ?reverse_involutive; assumption.
Qed.

Lemma retained_length_eq {A B} (xs : list A) (ys : list B) marks :
  length xs = length ys → length (retained xs marks) = length (retained ys marks).
Proof. rewrite /retained !length_reverse. apply keep_marked_length_same_mask. Qed.

Lemma retained_NoDup {A} (locs : list A) marks :
  NoDup locs → NoDup (retained locs marks).
Proof.
  rewrite /retained. intros Hlocs.
  induction (keep_marked_NoDup _ marks Hlocs) as [|l ls Hnot Hnd IH].
  - constructor.
  - rewrite reverse_cons. apply NoDup_snoc_local; first done.
    by rewrite elem_of_reverse.
Qed.

Lemma retained_Forall {A} (P : A → Prop) xs marks :
  Forall P xs → Forall P (retained xs marks).
Proof. rewrite /retained Forall_reverse. apply keep_marked_Forall. Qed.

Lemma retained_edges_valid locs nexts marks :
  length locs = length nexts →
  Forall (edges_valid locs) nexts → marks_closed_graph locs nexts marks →
  Forall (edges_valid (retained locs marks)) (retained nexts marks).
Proof.
  intros Hlen Hedges Hclosed.
  rewrite /retained Forall_reverse.
  eapply Forall_impl; first exact (marks_closed_graph_keep_valid _ _ _ Hlen Hedges Hclosed).
  intros ns Hns. unfold edges_valid in *.
  eapply Forall_impl; first exact Hns.
  intros e. unfold valid_target. by rewrite elem_of_reverse.
Qed.

Section sweep.
Context `{RRGS : !refinedrustGS Σ}.

Definition swept_edges nexts marks : iProp Σ :=
  [∗ list] chain ∈ keep_unmarked nexts marks, dead_edges chain.

Lemma swept_edges_prefix_step i nexts marks chain (m : bool) :
  nexts !! i = Some chain → marks !! i = Some m →
  swept_edges (take (S i) nexts) (take (S i) marks) ⊣⊢
    (if m then emp else dead_edges chain) ∗ swept_edges (take i nexts) (take i marks).
Proof.
  intros Hnext Hmark. rewrite /swept_edges /keep_unmarked.
  rewrite (take_S_r _ _ _ Hnext) (take_S_r _ _ _ Hmark) fmap_app /= keep_marked_app;
    last (rewrite length_fmap !length_take; apply lookup_lt_Some in Hnext, Hmark; lia).
  destruct m; simpl; rewrite ?app_nil_r ?left_id //.
  rewrite big_sepL_app /= right_id.
  iSplit; iIntros "[Hleft Hright]"; iFrame.
Qed.

Definition sweep_progress (π : thread_id) (sl esl : struct_layout_spec)
    i vals locs nexts marks : iProp Σ :=
  let alive := retained_prefix i locs marks in
  owned_nodes3 π sl esl (retained_prefix i vals marks) alive (retained_prefix i nexts marks)
    (replicate (length alive) false) ∗ sweep_freed 0 (take i locs) (take i marks) ∗ swept_edges (take i nexts) (take i marks).

Definition sweep_partition (π : thread_id) (sl esl : struct_layout_spec)
    i vals locs nexts marks : iProp Σ :=
  owned_nodes3 π sl esl (drop i vals) (drop i locs) (drop i nexts) (drop i marks) ∗
  sweep_progress π sl esl i vals locs nexts marks.

Lemma sweep_partition_init π sl esl vals locs nexts marks :
  owned_nodes3 π sl esl vals locs nexts marks -∗ sweep_partition π sl esl 0 vals locs nexts marks.
Proof.
  rewrite /sweep_partition /sweep_progress /retained_prefix /retained /sweep_freed /swept_edges /keep_unmarked /owned_nodes3 /=.
  rewrite !drop_0 !right_id. by iIntros "$".
Qed.

Lemma sweep_partition_done π sl esl i vals locs nexts marks :
  length locs = length vals → length nexts = length vals → length marks = length vals →
  i = length locs →
  sweep_partition π sl esl i vals locs nexts marks -∗
  owned_nodes3 π sl esl (retained vals marks) (retained locs marks) (retained nexts marks)
    (replicate (length (retained locs marks)) false) ∗ sweep_freed 0 locs marks ∗ swept_edges nexts marks.
Proof.
  intros Hvals Hnext Hmarks ->. rewrite /sweep_partition /sweep_progress /retained_prefix.
  repeat (rewrite take_ge; last lia).
  by iIntros "[_ $]".
Qed.

Lemma owned_nodes3_at_cursor π sl esl vals locs nexts marks i l :
  length locs = length vals → length nexts = length vals → length marks = length vals →
  locs !! i = Some l →
  owned_nodes3 π sl esl (drop i vals) (drop i locs) (drop i nexts) (drop i marks) -∗
  ∃ v ns m, ⌜vals !! i = Some v⌝ ∗ ⌜nexts !! i = Some ns⌝ ∗ ⌜marks !! i = Some m⌝ ∗
    owned_node3 π sl esl v l ns m (allocation_next locs i) ∗
    owned_nodes3 π sl esl (drop (S i) vals) (drop (S i) locs) (drop (S i) nexts) (drop (S i) marks).
Proof.
  intros Hvals Hnext Hmarks Hl.
  have Hi := lookup_lt_Some _ _ _ Hl.
  destruct (lookup_lt_is_Some_2 vals i) as [v Hv]; first lia.
  destruct (lookup_lt_is_Some_2 nexts i) as [ns Hns]; first lia.
  destruct (lookup_lt_is_Some_2 marks i) as [m Hm]; first lia.
  rewrite (drop_S _ _ _ Hv) (drop_S _ _ _ Hl) (drop_S _ _ _ Hns) (drop_S _ _ _ Hm).
  rewrite owned_nodes3_cons.
  iIntros "[Hnode Htail]". iExists v, ns, m. by iFrame.
Qed.

Lemma sweep_freed_prefix_step i locs marks l (m : bool) :
  locs !! i = Some l → marks !! i = Some m →
  sweep_freed (Σ:=Σ) 0 (take (S i) locs) (take (S i) marks) ⊣⊢
  (if m then emp else alloc_dead l) ∗ sweep_freed 0 (take i locs) (take i marks).
Proof.
  intros Hl Hm. rewrite /sweep_freed /keep_unmarked !drop_0.
  rewrite (take_S_r _ _ _ Hl) (take_S_r _ _ _ Hm) fmap_app /= keep_marked_app;
    last (rewrite length_fmap !length_take; apply lookup_lt_Some in Hl, Hm; lia).
  destruct m; simpl; rewrite ?app_nil_r ?left_id //.
  rewrite big_sepL_app /= right_id.
  iSplit; iIntros "[Hleft Hright]"; iFrame.
Qed.

Lemma sweep_progress_step π sl esl i vals locs nexts marks v l ns (m : bool) :
  vals !! i = Some v → locs !! i = Some l → nexts !! i = Some ns → marks !! i = Some m →
  (if m then owned_node3 π sl esl v l ns false (allocation_head (retained_prefix i locs marks))
   else alloc_dead l ∗ dead_edges ns) -∗
  sweep_progress π sl esl i vals locs nexts marks -∗ sweep_progress π sl esl (S i) vals locs nexts marks.
Proof.
  intros Hv Hl Hns Hm. rewrite /sweep_progress.
  rewrite (retained_prefix_step _ _ _ _ _ Hv Hm) (retained_prefix_step _ _ _ _ _ Hl Hm)
    (retained_prefix_step _ _ _ _ _ Hns Hm) (sweep_freed_prefix_step _ _ _ _ _ Hl Hm) (swept_edges_prefix_step _ _ _ _ _ Hns Hm).
  destruct m; simpl.
  - rewrite owned_nodes3_cons. iIntros "Hnode (Hkept & Hfreed & Hdead)". iFrame.
  - iIntros "[Hdead Hedges] (Hkept & Hfreed & Hdead_edges)". iFrame.
Qed.

End sweep.
