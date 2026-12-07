From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs sweep_contract.

Definition valid_target (locs : list loc) (l : loc) : Prop :=
  l = NULL_loc ∨ l ∈ locs.

Definition edges_valid (locs : list loc) (ns : loc * loc) : Prop :=
  valid_target locs ns.1 ∧ valid_target locs ns.2.

Definition edge2 (locs : list loc) (nexts : list (loc * loc)) (from to : loc) : Prop :=
  ∃ i ns, locs !! i = Some from ∧ nexts !! i = Some ns ∧
    (to = ns.1 ∨ to = ns.2) ∧ to ∈ locs.

Inductive reachable2 (locs : list loc) (nexts : list (loc * loc)) (root : loc) : loc → Prop :=
| reachable2_root : root ∈ locs → reachable2 locs nexts root root
| reachable2_step from to :
    reachable2 locs nexts root from →
    edge2 locs nexts from to →
    reachable2 locs nexts root to.

Lemma reachable2_trans locs nexts root mid target :
  reachable2 locs nexts root mid → reachable2 locs nexts mid target →
  reachable2 locs nexts root target.
Proof. intros Hmid Htarget. induction Htarget; eauto using reachable2_step. Qed.

Definition marked2 (locs : list loc) (marks : list bool) (l : loc) : Prop :=
  l ∈ keep_marked locs marks.

Local Instance marked2_dec locs marks l : Decision (marked2 locs marks l).
Proof. unfold marked2. apply _. Defined.

Definition marks_closed2 locs nexts marks : Prop :=
  ∀ from to, marked2 locs marks from → edge2 locs nexts from to → marked2 locs marks to.

(*
  mark_from2 locs nexts node before after
    node からマーク処理を行うと，マークリスト before が after になる
*)
Inductive mark_from2 (locs : list loc) (nexts : list (loc * loc)) :
    loc → list bool → list bool → Prop :=
(* node が null *)
| mark_from2_null marks : mark_from2 locs nexts NULL_loc marks marks
(* 既に来訪済み *)
| mark_from2_seen node i marks :
    locs !! i = Some node → marks !! i = Some true →
    mark_from2 locs nexts node marks marks
(* 初来訪 *)
| mark_from2_visit node i left right before middle after :
    locs !! i = Some node → before !! i = Some false →
    nexts !! i = Some (left, right) →
    (* left 実行後 before が middle になり*)
    mark_from2 locs nexts left (<[i := true]> before) middle →
    (* right 実行後 middle が after になれば *)
    mark_from2 locs nexts right middle after →
    (* 処理全体で before が after に *)
    mark_from2 locs nexts node before after.

Lemma marked2_lookup locs marks i node :
  locs !! i = Some node → marks !! i = Some true → marked2 locs marks node.
Proof. intros. apply elem_of_keep_marked. eauto. Qed.

Lemma marked2_insert locs marks i node l :
  locs !! i = Some node → (i < length marks)%nat →
  marked2 locs (<[i := true]> marks) l ↔ l = node ∨ marked2 locs marks l.
Proof.
  intros Hnode Hbound. unfold marked2. rewrite !elem_of_keep_marked.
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

Lemma target_from_lookup locs nexts i ns :
  Forall (edges_valid locs) nexts → nexts !! i = Some ns → edges_valid locs ns.
Proof. rewrite Forall_lookup. eauto. Qed.

Lemma no_null_member (locs : list loc) :
  Forall (λ l, loc_a l ≠ 0) locs → NULL_loc ∉ locs.
Proof. rewrite Forall_forall. intros Hnon Hin. apply (Hnon _ Hin). reflexivity. Qed.

Lemma all_unmarked_not_marked locs marks l :
  all_unmarked marks → ¬ marked2 locs marks l.
Proof.
  unfold all_unmarked, marked2. rewrite Forall_lookup elem_of_keep_marked.
  intros Hunmarked (i & _ & Hmark). specialize (Hunmarked _ _ Hmark). discriminate.
Qed.

Lemma mark_from2_properties locs nexts node before after :
  NoDup locs →
  NULL_loc ∉ locs →
  mark_from2 locs nexts node before after →
  (∀ l, marked2 locs before l → marked2 locs after l) ∧
  (node ∈ locs → marked2 locs after node) ∧
  (∀ l, marked2 locs after l → ¬ marked2 locs before l →
    reachable2 locs nexts node l) ∧
  (∀ l to, marked2 locs after l → ¬ marked2 locs before l →
    edge2 locs nexts l to → marked2 locs after to).
Proof.
  intros Hunique Hnonnull Hvisit.
  induction Hvisit as
    [marks|node i marks Hloc Hseen
    |node i left right before middle after Hloc Hunseen Hedges Hleft IHleft Hright IHright].
  - naive_solver.
  - split; [done|]. split; [intros; eauto using marked2_lookup|]. naive_solver.
  - destruct IHleft as (Hmono_left & Hstart_left & Hsound_left & Hclosed_left).
    destruct IHright as (Hmono_right & Hstart_right & Hsound_right & Hclosed_right).
    have Hbound : (i < length before)%nat by eauto using lookup_lt_Some.
    have Hinsert l := marked2_insert locs before i node l Hloc Hbound.
    have Hnode : node ∈ locs by eauto using list_elem_of_lookup_2.
    have Hto_left : left ∈ locs → edge2 locs nexts node left.
    { intros. exists i, (left, right). simpl. auto. }
    have Hto_right : right ∈ locs → edge2 locs nexts node right.
    { intros. exists i, (left, right). simpl. auto. }
    have Hreachable_node : reachable2 locs nexts node node by constructor.
    split.
    { intros l Hl. apply Hmono_right, Hmono_left, Hinsert. eauto. }
    split.
    { intros _. apply Hmono_right, Hmono_left, Hinsert. eauto. }
    split.
    + intros l Hafter Hbefore.
      destruct (decide (marked2 locs middle l)) as [Hmid|Hmid].
      * destruct (decide (marked2 locs (<[i := true]> before) l)) as [Hnew|Hnew].
        -- apply Hinsert in Hnew as [->|Hbad]; [done|contradiction].
        -- have Hreach := Hsound_left l Hmid Hnew.
           apply (reachable2_trans locs nexts node left l); last done.
           apply (reachable2_step _ _ _ node); first done.
           apply Hto_left. clear -Hreach. induction Hreach; assumption.
      * have Hreach := Hsound_right l Hafter Hmid.
        apply (reachable2_trans locs nexts node right l); last done.
        apply (reachable2_step _ _ _ node); first done.
        apply Hto_right. clear -Hreach. induction Hreach; assumption.
    + intros l to Hafter Hbefore Hedge.
      destruct (decide (marked2 locs middle l)) as [Hmid|Hmid].
      * destruct (decide (marked2 locs (<[i := true]> before) l)) as [Hnew|Hnew].
        -- apply Hinsert in Hnew as [->|Hbad]; last contradiction.
           destruct Hedge as (j & ns & Hj & Hns & Hto & Hmem).
           have Heq : j = i by eauto using NoDup_lookup.
           subst j.
           have Hpair : ns = (left, right) by congruence.
           subst ns.
           destruct Hto as [Heq|Heq]; subst to; simpl in *; eauto.
        -- apply Hmono_right. eauto.
      * eauto.
Qed.

Lemma mark_from2_exact locs nexts root before after :
  NoDup locs → NULL_loc ∉ locs → all_unmarked before →
  mark_from2 locs nexts root before after →
  marks_closed2 locs nexts after ∧
  (∀ l, reachable2 locs nexts root l ↔ marked2 locs after l).
Proof.
  intros Hunique Hnonnull Hunmarked Hvisit.
  destruct (mark_from2_properties _ _ _ _ _ Hunique Hnonnull Hvisit)
    as (_ & Hstart & Hsound & Hclosed).
  have Hnone l : ¬ marked2 locs before l by eauto using all_unmarked_not_marked.
  have Hclosure : marks_closed2 locs nexts after by (intros ???; eauto).
  split; first done.
  intros l. split; last eauto.
  intros Hreach. induction Hreach; eauto.
Qed.

Lemma marks_closed2_keep_valid locs nexts marks :
  length locs = length nexts →
  Forall (edges_valid locs) nexts →
  marks_closed2 locs nexts marks →
  Forall (edges_valid (keep_marked locs marks)) (keep_marked nexts marks).
Proof.
  intros Hlen Hvalid Hclosed. apply Forall_forall.
  intros ns (i & Hnext & Hmark)%elem_of_keep_marked.
  have Hvalid_ns := target_from_lookup _ _ _ _ Hvalid Hnext.
  destruct Hvalid_ns as [Hleft Hright].
  unfold marks_closed2 in Hclosed.
  have Htarget l :
    (l = ns.1 ∨ l = ns.2) → valid_target locs l → valid_target (keep_marked locs marks) l.
  { intros Hedge [->|Hmem]; first by left.
    right. destruct (locs !! i) as [from|] eqn:Hfrom.
    - apply (Hclosed from l); [eauto using marked2_lookup|].
      exists i, ns. auto.
    - (* Alignment rules out this case for the heap. *)
      exfalso. apply lookup_ge_None in Hfrom. apply lookup_lt_Some in Hnext. lia. }
  split; eauto.
Qed.

Lemma filtered_reachability locs nexts marks root :
  NoDup locs →
  (∀ l, reachable2 locs nexts root l ↔ marked2 locs marks l) →
  ∀ l, reachable2 (keep_marked locs marks) (keep_marked nexts marks) root l ↔
    reachable2 locs nexts root l.
Proof.
  intros Hunique Hexact l. split; intros Hreach; induction Hreach.
  - constructor. apply elem_of_keep_marked in H as (i & Hi & _).
    eauto using list_elem_of_lookup_2.
  - apply (reachable2_step _ _ _ from); first done.
    destruct H as (j & ns & Hj & Hns & Htarget & Hmem).
    destruct (keep_marked_lookup_pair locs nexts marks j from ns Hj Hns)
      as (i & Hi & Hni & Hmark).
    exists i, ns. repeat split; try done.
    apply elem_of_keep_marked in Hmem as (k & Hk & _).
    eauto using list_elem_of_lookup_2.
  - constructor. apply Hexact. by constructor.
  - apply (reachable2_step _ _ _ from); first done.
    destruct H as (i & ns & Hi & Hns & Htarget & Hmem).
    have Hfrom : marked2 locs marks from by (apply Hexact; done).
    apply elem_of_keep_marked in Hfrom as (k & Hk & Hmark).
    have Heq : k = i by eauto using NoDup_lookup.
    subst k.
    destruct (keep_marked_lookup_pair_intro locs nexts marks i from ns Hi Hns Hmark)
      as (j & Hj & Hnj).
    exists j, ns. repeat split; try done.
    apply Hexact. eapply reachable2_step; first exact Hreach.
    exists i, ns. auto.
Qed.
