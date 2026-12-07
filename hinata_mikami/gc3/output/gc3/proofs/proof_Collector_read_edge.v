From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_read_edge.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_read_edge_proof (π : thread_id) :
  Collector_read_edge_lemma π.
Proof.
  Collector_read_edge_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.
  iRename select (owned_nodes3 _ _ _ _ _ _ _) into "Hnodes".
  iDestruct (owned_nodes3_access_edges π Node_sls Edge_sls vals locs nexts marks i chain
    Hsource Hedges with "Hnodes") as "[Hchain Hclose]".
  iDestruct (owned_edges_access π Edge_sls chain j cursor target Hentry with "Hchain")
    as "[(%Hlive & Hcell & Hfree) Hedge_close]".
  apply_update updateable_strip_guards.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iRename select (cursor ◁ₗ[_, Owned] _ @ _)%I into "Hcell".
  iAcquireCredits as "Hcredit".
  iApply prove_with_subtype_default.
  iSplitL "Hclose Hedge_close Hcell Hfree Hcredit".
  {
    iApply "Hclose". iApply "Hedge_close".
    rewrite /owned_edge. iFrame "Hfree". iSplitR; first done.
    iApply guarded_intro. iFrame.
  }
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
