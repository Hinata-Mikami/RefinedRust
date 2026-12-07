From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_sweep.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_sweep_proof (π : thread_id) :
  Collector_sweep_lemma π.
Proof.
  Collector_sweep_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_i 0%nat.
  have Hinitial_head : allocation_head locs = allocation_head (drop 0 locs) by rewrite drop_0.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iApply prove_with_subtype_default.
  iSplitL ""; first by rewrite /retained_prefix /retained /owned_nodes3.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iApply prove_with_subtype_default.
  iSplitL ""; first by rewrite /sweep_freed /keep_unmarked /=.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iApply prove_with_subtype_default.
  iSplitL ""; first by rewrite /swept_edges /keep_unmarked /=.
  1: rep <-! <3000 liRStep.
  - have Hdone := allocation_cursor_done locs i Hnonnull Hindex ltac:(assumption).
    have Hkept : retained_prefix i locs marks = retained locs marks.
    { rewrite /retained_prefix !take_ge; try reflexivity; lia. }
    rep liRStep; liShow.
    iRename select (owned_nodes3 _ _ _ (drop i vals) _ _ _) into "Htail".
    iRename select (owned_nodes3 _ _ _ (retained_prefix i vals marks) _ _ _) into "Hkept".
    iRename select (sweep_freed 0 (take i locs) (take i marks)) into "Hfreed".
    iRename select (swept_edges (take i nexts) (take i marks)) into "Hdead_edges".
    iAssert (sweep_partition π Node_sls Edge_sls i vals locs nexts marks)
      with "[Htail Hkept Hfreed Hdead_edges]" as "Hpart".
    { rewrite /sweep_partition /sweep_progress. iFrame. }
    iDestruct (sweep_partition_done π Node_sls Edge_sls i vals locs nexts marks
      Hlen_locs Hlen_nexts Hlen_marks Hdone with "Hpart") as "(Hnodes & Hfreed & Hdead_edges)".
    iApply prove_with_subtype_default.
    iSplitL "Hnodes"; first iExact "Hnodes".
    1: rep <-! <3000 liRStep.
  - repeat lazymatch goal with
    | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
    | _ => liRStep
    end.
    liShow.
    have Hlookup : locs !! i = Some (allocation_head (drop i locs)).
    { apply allocation_cursor_live. assumption. }
    iRename select (owned_nodes3 _ _ _ (drop i vals) _ _ _) into "Htail".
    iRename select (owned_nodes3 _ _ _ (retained_prefix i vals marks) _ _ _) into "Hkept".
    iRename select (sweep_freed 0 (take i locs) (take i marks)) into "Hfreed".
    iRename select (swept_edges (take i nexts) (take i marks)) into "Hdead_edges".
    iAssert (sweep_progress π Node_sls Edge_sls i vals locs nexts marks)
      with "[Hkept Hfreed Hdead_edges]" as "Hprocessed".
    { rewrite /sweep_progress. iFrame. }
    iDestruct (owned_nodes3_at_cursor π Node_sls Edge_sls vals locs nexts marks i
      (allocation_head (drop i locs)) Hlen_locs Hlen_nexts Hlen_marks Hlookup with "Htail")
      as (payload ns marked) "(%Hpayload & %Hedges & %Hmarked & [Hguard [Hfree Hchain]] & Htail)".
    apply_update updateable_strip_guards.
    1: rep <-! <3000 liRStep.
    + liShow.
      iRename select ((allocation_head (drop i locs)) ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
      iAcquireCredits as "Hcredit".
      iAssert (owned_node3 π Node_sls Edge_sls payload (allocation_head (drop i locs)) ns false
        (allocation_head (retained_prefix i locs marks)))
        with "[Hnode Hcredit Hfree Hchain]" as "Hsurvivor".
      { rewrite /owned_node3. iFrame "Hfree Hchain". iApply guarded_intro. iFrame. }
      iPoseProof (sweep_progress_step π Node_sls Edge_sls i vals locs nexts marks payload
        (allocation_head (drop i locs)) ns true Hpayload Hlookup Hedges Hmarked
        with "Hsurvivor Hprocessed") as "Hprogress".
      iEval (rewrite /sweep_progress) in "Hprogress".
      iDestruct "Hprogress" as "(Hkept & Hfreed & Hdead_edges)".
      rep liRStep; liShow.
      liInst Hevar_i (S i).
      have Hnew_head : allocation_head (retained_prefix (S i) locs marks) =
        allocation_head (drop i locs).
      { rewrite (retained_prefix_step _ _ _ _ _ Hlookup Hmarked). reflexivity. }
      1: rep <-! <3000 liRStep.
    + rep liRStep; liShow.
      liInst Hevar_i (S i).
      have Hkept_next : retained_prefix (S i) locs marks = retained_prefix i locs marks.
      { by rewrite (retained_prefix_step _ _ _ _ _ Hlookup Hmarked). }
      rep liRStep; liShow.
      iRename select (alloc_alive _ (DfracOwn 1) false) into "Hdead".
      iAssert (alloc_dead (allocation_head (drop i locs))) with "[Hdead]" as "Hdead".
      { rewrite /alloc_dead. iExists x. iFrame. done. }
      iRename select (dead_edges ns) into "Hchain_dead".
      iPoseProof (sweep_progress_step π Node_sls Edge_sls i vals locs nexts marks payload
        (allocation_head (drop i locs)) ns false Hpayload Hlookup Hedges Hmarked
        with "[Hdead Hchain_dead] Hprocessed") as "Hprogress"; first by iFrame.
      iEval (rewrite /sweep_progress) in "Hprogress".
      iDestruct "Hprogress" as "(Hkept & Hfreed & Hdead_edges)".
      1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try congruence.
  have Hlayout : struct_layout_spec_has_layout Node_sls Node_sl by assumption.
  have Hmember : ("value", IntSynType I32) ∈ Node_sls.(sls_fields).
  { rewrite /Node_sls /=. set_solver. }
  have Hsize := value_layout_size_positive Node_sls Node_sl Hmember Hlayout.
  change (0 < sum_list (ly_size <$> (sl_members Node_sl).*2))%nat in Hsize.
  lia.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
