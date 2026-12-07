From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs sweep_contract.
From hinata_mikami.gc3.theories Require Import graph.
From hinata_mikami.gc3.theories Require Import roots.

Definition can_change_root (add : bool) (count : Z) : bool :=
  if add then bool_decide (count < MaxInt usize) else bool_decide (0 < count).

Definition change_root_payload (add : bool) (payload : Z * Z) : Z * Z :=
  if can_change_root add payload.2
  then (payload.1, if add then payload.2 + 1 else payload.2 - 1)
  else payload.

Definition root_candidate (node : loc) (payload : Z * Z) : loc :=
  if bool_decide (0 < payload.2) then node else NULL_loc.

Definition root_scan (locs : list loc) (vals : list (Z * Z)) : list loc :=
  zip_with root_candidate locs vals.

Definition positive_root (locs : list loc) (vals : list (Z * Z)) root : Prop :=
  ∃ i payload, locs !! i = Some root ∧ vals !! i = Some payload ∧ 0 < payload.2.

Definition reachable_counted locs nexts vals target : Prop :=
  ∃ root, positive_root locs vals root ∧ reachable_node locs nexts root target.

Lemma root_scan_length locs vals :
  length locs = length vals → length (root_scan locs vals) = length locs.
Proof. intros Hlen. unfold root_scan. apply length_zip_with_l. lia. Qed.

Lemma root_scan_lookup locs vals i node payload :
  locs !! i = Some node → vals !! i = Some payload →
  root_scan locs vals !! i = Some (root_candidate node payload).
Proof. intros Hl Hv. by rewrite /root_scan lookup_zip_with Hl Hv. Qed.

Lemma root_candidate_valid locs i node payload :
  locs !! i = Some node → valid_target locs (root_candidate node payload).
Proof.
  intros Hl. unfold root_candidate. case_bool_decide.
  - right. eauto using list_elem_of_lookup_2.
  - by left.
Qed.

Lemma root_scan_reachable locs nexts vals target :
  NULL_loc ∉ locs →
  reachable_roots locs nexts (root_scan locs vals) target ↔
  reachable_counted locs nexts vals target.
Proof.
  intros Hnonnull. split.
  - intros (root & Hmember & Hreach).
    apply list_elem_of_lookup_1 in Hmember as [i Hcandidate].
    apply lookup_zip_with_Some in Hcandidate as (node & payload & -> & Hl & Hv).
    unfold root_candidate in Hreach. case_bool_decide as Hpositive.
    + exists node. split; last done. exists i, payload. done.
    + exfalso. apply Hnonnull. by induction Hreach.
  - intros (root & (i & payload & Hl & Hv & Hpositive) & Hreach).
    exists root. split; last done.
    have Hcandidate := root_scan_lookup locs vals i root payload Hl Hv.
    rewrite /root_candidate bool_decide_true in Hcandidate; last done.
    eauto using list_elem_of_lookup_2.
Qed.

Lemma filtered_positive_root locs vals marks root :
  NoDup locs →
  (positive_root locs vals root → is_marked locs marks root) →
  positive_root (keep_marked locs marks) (keep_marked vals marks) root ↔
  positive_root locs vals root.
Proof.
  intros Hunique Hpreserve. split.
  - intros (j & payload & Hl & Hv & Hpos).
    destruct (keep_marked_lookup_pair locs vals marks j root payload Hl Hv)
      as (i & Hi & Hp & _).
    exists i, payload. done.
  - intros Hroot.
    pose proof (Hpreserve Hroot) as Hkept.
    destruct Hroot as (i & payload & Hl & Hv & Hpos).
    apply elem_of_keep_marked in Hkept as (k & Hk & Hm).
    have Hki : k = i by eauto using NoDup_lookup.
    subst k.
    destruct (keep_marked_lookup_pair_intro locs vals marks i root payload Hl Hv Hm)
      as (j & Hj & Hp).
    exists j, payload. done.
Qed.

Lemma filtered_counted_reachability locs nexts vals marks :
  NoDup locs →
  (∀ l, reachable_counted locs nexts vals l ↔ is_marked locs marks l) →
  ∀ l,
    reachable_counted (keep_marked locs marks) (keep_marked nexts marks)
      (keep_marked vals marks) l ↔ reachable_counted locs nexts vals l.
Proof.
  intros Hunique Hexact target.
  have Hkeep root : positive_root locs vals root → ∀ l,
    reachable_node locs nexts root l → is_marked locs marks l.
  { intros Hroot l Hreach. apply Hexact. exists root. done. }
  have Hroot_filter root := filtered_positive_root locs vals marks root Hunique.
  have Hroot_equiv root : positive_root (keep_marked locs marks) (keep_marked vals marks) root ↔
    positive_root locs vals root.
  {
    apply Hroot_filter. intros Hroot.
    apply (Hkeep root Hroot). constructor.
    destruct Hroot as (i & payload & Hloc & _). eauto using list_elem_of_lookup_2.
  }
  split.
  - intros (root & Hfiltered & Hreach).
    apply Hroot_equiv in Hfiltered as Hroot.
    exists root. split; first done.
    apply (proj1 (filtered_root_paths _ _ _ _ Hunique (Hkeep root Hroot) target)).
    exact Hreach.
  - intros (root & Hroot & Hreach).
    exists root. split; first by apply Hroot_equiv.
    apply (proj2 (filtered_root_paths _ _ _ _ Hunique (Hkeep root Hroot) target)).
    exact Hreach.
Qed.
