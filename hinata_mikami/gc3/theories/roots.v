From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs sweep_contract.
From hinata_mikami.gc3.theories Require Import graph.

Definition reachable_roots locs nexts (roots : list loc) target : Prop :=
  ∃ root, root ∈ roots ∧ reachable_node locs nexts root target.

Definition mark_roots_rel locs nexts before roots after := mark_walk locs nexts roots before after.

Lemma mark_roots_take_step locs nexts roots before middle after i root :
  roots !! i = Some root →
  mark_roots_rel locs nexts before (take i roots) middle →
  mark_walk locs nexts [root] middle after →
  mark_roots_rel locs nexts before (take (S i) roots) after.
Proof.
  intros Hroot Hprefix Hmark.
  rewrite (take_S_r _ _ _ Hroot).
  unfold mark_roots_rel in *. eauto using mark_walk_app.
Qed.

Lemma mark_roots_exact locs nexts roots before after :
  NoDup locs → NULL_loc ∉ locs → all_unmarked before →
  mark_roots_rel locs nexts before roots after →
  marks_closed_graph locs nexts after ∧
  (∀ target, reachable_roots locs nexts roots target ↔ is_marked locs after target).
Proof.
  intros Hunique Hnonnull Hunmarked Htraversal.
  destruct (mark_walk_exact _ _ _ _ _ Hunique Hnonnull Htraversal) as [Hclosed Hexact].
  { intros from to Hmarked _. exfalso. eapply all_unmarked_not_marked; eassumption. }
  split; first done. intros l. rewrite -Hexact. split.
  - intros (root & Hin & Hreach). exists root. split; [by right|done].
  - intros (root & [Hmarked|Hin] & Hreach).
    + exfalso. eapply all_unmarked_not_marked; eassumption.
    + exists root. done.
Qed.

(* For a selected root, all its old paths survive when all its reachable
   nodes are retained. Other roots can contribute additional retained nodes. *)
Lemma filtered_root_paths locs nexts marks root :
  NoDup locs →
  (∀ l, reachable_node locs nexts root l → is_marked locs marks l) →
  ∀ l, reachable_node (keep_marked locs marks) (keep_marked nexts marks) root l ↔
    reachable_node locs nexts root l.
Proof.
  intros Hunique Hkeep l. split; intros Hreach; induction Hreach.
  - constructor. apply elem_of_keep_marked in H as (i & Hi & _).
    eauto using list_elem_of_lookup_2.
  - apply (reachable_node_step _ _ _ from); first done.
    destruct H as (j & ns & Hj & Hns & Htarget & Hmem).
    destruct (keep_marked_lookup_pair locs nexts marks j from ns Hj Hns)
      as (i & Hi & Hni & Hmark).
    exists i, ns. repeat split; try done.
    apply elem_of_keep_marked in Hmem as (k & Hk & _).
    eauto using list_elem_of_lookup_2.
  - constructor. apply Hkeep. by constructor.
  - apply (reachable_node_step _ _ _ from); first done.
    destruct H as (i & ns & Hi & Hns & Htarget & Hmem).
    have Hfrom : is_marked locs marks from by auto.
    apply elem_of_keep_marked in Hfrom as (k & Hk & Hmark).
    have Heq : k = i by eauto using NoDup_lookup.
    subst k.
    destruct (keep_marked_lookup_pair_intro locs nexts marks i from ns Hi Hns Hmark)
      as (j & Hj & Hnj).
    exists j, ns. repeat split; try done.
    apply Hkeep. eapply reachable_node_step; first exact Hreach.
    exists i, ns. auto.
Qed.

Lemma filtered_roots_reachability locs nexts roots marks :
  NoDup locs →
  (∀ l, reachable_roots locs nexts roots l ↔ is_marked locs marks l) →
  ∀ l,
    reachable_roots (keep_marked locs marks) (keep_marked nexts marks) roots l ↔
    reachable_roots locs nexts roots l.
Proof.
  intros Hunique Hexact l.
  have Hkeep root : root ∈ roots → ∀ target,
    reachable_node locs nexts root target → is_marked locs marks target.
  { intros Hin target Hreach. apply Hexact. exists root. done. }
  split; intros (root & Hin & Hreach); exists root; split; try exact Hin.
  - apply (proj1 (filtered_root_paths _ _ _ _ Hunique (Hkeep root Hin) l)).
    exact Hreach.
  - apply (proj2 (filtered_root_paths _ _ _ _ Hunique (Hkeep root Hin) l)).
    exact Hreach.
Qed.
