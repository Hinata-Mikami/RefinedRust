From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_alloc.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Local Lemma list_fmap_prod_eta {A B} (xs : list (A * B)) :
  (λ p, (p.1, p.2)) <$> xs = xs.
Proof. induction xs as [|[x y] xs IH]; csimpl; congruence. Qed.

#[local] Hint Rewrite @list_fmap_prod_eta : lithium_rewrite.

Local Lemma list_fmap_prod_eta_nested {A B} (xs : list (list (A * B))) :
  ((λ ys : list (A * B), (λ p, (p.1, p.2)) <$> ys) <$> xs) = xs.
Proof. induction xs as [|x xs IH]; csimpl; first done. by rewrite list_fmap_prod_eta IH. Qed.

#[local] Hint Rewrite @list_fmap_prod_eta_nested : lithium_rewrite.

Lemma Collector_alloc_proof (π : thread_id) :
  Collector_alloc_lemma π.
Proof.
  Collector_alloc_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x1 ((v, 0) :: h).
  liInst Hevar_x2 (x' :: h0).
  liInst Hevar_x0 ([] :: h1).
  liInst Hevar_x3 (false :: h2).
  autorewrite with lithium_rewrite in Hnext_valid.
  have Hvalid : Forall (edges_valid (x' :: h0)) ([] :: h1).
  {
    constructor; first constructor.
    eapply Forall_impl; first exact Hnext_valid.
    intros ns Hns. eapply Forall_impl; first exact Hns.
    intros e. unfold valid_target. set_solver.
  }
  1: rep <-! <3000 liRStep.
  1: rep liRStep; liShow.
  iRename select (owned_nodes3 _ _ _ _ _ _ _) into "Hnodes".
  iEval (autorewrite with lithium_rewrite) in "Hnodes".
  iRename select (x' ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
  iRename select (freeable_nz x' _ _ _) into "Hfree".
  have Hlayout : struct_layout_spec_has_layout Node_sls Node_sl.
  { unfold CACHED in *. assumption. }
  have Hsize : (0 < ly_size (use_layout_alg' Node_sls))%nat.
  {
    rewrite /use_layout_alg' (use_struct_layout_alg_Some_inv _ _ Hlayout).
    apply (value_layout_size_positive Node_sls Node_sl); last done.
    rewrite /Node_sls /=. set_solver.
  }
  iDestruct (owned_nodes3_fresh π Node_sls Edge_sls h h0 h1 h2 x'
    Hlen_locs Hsize with "Hfree Hnodes") as "(%Hfresh & Hfree & Hnodes)".
  have Hnew_nodup : NoDup (x' :: h0) by constructor.
  have Hnew_nonnull : Forall (λ l, loc_a l ≠ 0) (x' :: h0) by constructor.
  iAcquireCredits as "Hcredit".
  iApply prove_with_subtype_default.
  iSplitL "Hnode Hfree Hnodes Hcredit".
  {
    rewrite owned_nodes3_cons /owned_node3. iFrame "Hnodes Hfree".
    iSplitL "Hnode Hcredit".
    - iApply guarded_intro. iFrame.
    - by rewrite /owned_edges.
  }
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
