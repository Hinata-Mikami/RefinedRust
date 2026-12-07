From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_add_next.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_add_next_proof (π : thread_id) :
  Collector_add_next_lemma π.
Proof.
  Collector_add_next_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.
  iRename select (collector ◁ₗ[_, Owned] _ @ _)%I into "Hcollector".
  apply_update updateable_add_fupd.
  iMod (ex_plain_t_destruct_owned with "Hcollector") as (r) "(Hinv & Hcollector)"; first done.
  iDestruct "Hinv" as "(%Hr & _ & _ & _ & _ & Hnodes & _ & _ & _)".
  subst r.
  iModIntro.
  iDestruct (owned_nodes3_update π Node_sls Edge_sls vals locs nexts marks i node
    with "Hnodes") as (payload ns mark) "(%Hns & %Hmark & [Hguard [Hfree Hchain]] & Hclose)";
    [done|lia|].
  have Hes : ns = old by congruence. subst ns.
  apply_update updateable_strip_guards.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x x'.
  have Hold_valid := (proj1 (Forall_lookup _ _) Hnext_valid) _ _ Hedges.
  have Hvalid : Forall (edges_valid locs) (<[i := (x', target) :: old]> nexts).
  { apply Forall_insert; first done. constructor; assumption. }
  rep liRStep; liShow.
  iRename select (x' ◁ₗ[_, Owned] _ @ _)%I into "Hcell".
  iRename select (freeable_nz x' _ _ _) into "Hcell_free".
  iAcquireCredits as "Hcell_credit".
  iAssert (owned_edges π Edge_sls ((x', target) :: old))
    with "[Hcell Hcell_free Hcell_credit Hchain]" as "Hnew_chain".
  {
    rewrite owned_edges_cons /owned_edge.
    iFrame "Hchain Hcell_free". iSplitR; first done.
    iApply guarded_intro. iFrame.
  }
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
  iAcquireCredits as "Hcredit".
  iApply prove_with_subtype_after_fupd.
  iSplitL "Hnode Hfree Hcredit Hclose Hnew_chain".
  {
    iMod (refold_counted_node _ _ payload node ((x', target) :: old) with "Hnode") as "Hnode".
    iModIntro.
    iPoseProof ("Hclose" $! ((x', target) :: old) mark with "[Hnode Hfree Hcredit Hnew_chain]") as "Hnodes".
    { rewrite /owned_node3. iFrame "Hfree Hnew_chain". iApply guarded_intro. iFrame. }
    iEval (rewrite (list_insert_id _ _ _ Hmark)) in "Hnodes". iExact "Hnodes".
  }
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
