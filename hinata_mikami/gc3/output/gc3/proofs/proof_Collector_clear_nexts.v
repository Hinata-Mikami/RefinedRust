From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_clear_nexts.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_clear_nexts_proof (π : thread_id) :
  Collector_clear_nexts_lemma π.
Proof.
  Collector_clear_nexts_prelude.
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
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
  iAcquireCredits as "Hcredit".
  iApply prove_with_subtype_after_fupd.
  iSplitL "Hnode Hfree Hcredit Hclose".
  {
    iMod (refold_counted_node _ _ payload node ([] : list edge_entry) with "Hnode") as "Hnode".
    iModIntro.
    iPoseProof ("Hclose" $! ([] : list edge_entry) mark with "[Hnode Hfree Hcredit]") as "Hnodes".
    { rewrite /owned_node3. rewrite /owned_edges /=. iFrame "Hfree". iApply guarded_intro. iFrame. }
    iEval (rewrite (list_insert_id _ _ _ Hmark)) in "Hnodes". iExact "Hnodes".
  }
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (apply Forall_insert; [assumption | constructor]).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
