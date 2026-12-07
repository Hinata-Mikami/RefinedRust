From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_drop_edges.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma drop_edges_proof (π : thread_id) :
  drop_edges_lemma π.
Proof.
  drop_edges_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.
  iRename select (owned_edges _ _ _) into "Hedges".
  iDestruct (owned_edges_nonnull with "Hedges") as "[%Hnonnull Hedges]".
  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_i 0%nat.
  have Hstart : edge_head chain = edge_head (drop 0 chain) by rewrite drop_0.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iApply prove_with_subtype_default.
  iSplitL ""; first by rewrite /dead_edges /=.
  1: rep <-! <3000 liRStep.
  - have Hdone := edge_cursor_done chain i Hnonnull Hindex ltac:(assumption).
    rep liRStep; liShow.
    iRename select (dead_edges (take i chain)) into "Hdead".
    iEval (rewrite take_ge; last lia) in "Hdead".
    1: rep <-! <3000 liRStep.
  - repeat lazymatch goal with
    | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
    | _ => liRStep
    end.
    liShow.
    have Hentry : chain !! i = Some (edge_head (drop i chain), (chain !!! i).2).
    { apply edge_cursor_live_total. assumption. }
    have Hnext_index : (S i ≤ length chain)%nat := lookup_lt_Some _ _ _ Hentry.
    iRename select (owned_edges _ _ (drop i chain)) into "Hedges".
    iEval (rewrite (drop_S _ _ _ Hentry) owned_edges_cons) in "Hedges".
    iDestruct "Hedges" as "[(%Hlive & Hcell & Hfree) Htail]".
    apply_update updateable_strip_guards.
    1: rep <-! <3000 liRStep.
    1: rep liRStep; liShow.
    liInst Hevar_i (S i).
    rep liRStep; liShow.
    iRename select (alloc_alive _ (DfracOwn 1) false) into "Hdead".
    iRename select (dead_edges (take i chain)) into "Hprefix".
    iAssert (dead_edges (take (S i) chain)) with "[Hprefix Hdead]" as "Hfreed".
    {
      rewrite (dead_edges_step _ _ _ _ Hentry).
      iFrame "Hprefix". iExists x. by iFrame.
    }
    1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try exact (lookup_lt_Some _ _ _ Hentry).
  have Hlayout : struct_layout_spec_has_layout Edge_sls Edge_sl by assumption.
  have Hmember : ("target", PtrSynType) ∈ Edge_sls.(sls_fields).
  { rewrite /Edge_sls /=. apply elem_of_cons. by left. }
  have Hsize := edge_layout_size_positive Edge_sls Edge_sl Hmember Hlayout.
  change (0 < sum_list (ly_size <$> (sl_members Edge_sl).*2))%nat in Hsize.
  lia.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
