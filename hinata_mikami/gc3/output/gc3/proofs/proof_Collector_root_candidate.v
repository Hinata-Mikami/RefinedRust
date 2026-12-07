From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_root_candidate.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Local Ltac close_root_candidate node ns payload count Hpayload :=
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode";
  iAcquireCredits as "Hcredit";
  iApply prove_with_subtype_after_fupd;
  iSplitL "Hclose Hnode Hfree Hchain Hcredit";
  [ iMod (refold_counted_node _ _ (payload, count) _ ns with "Hnode") as "Hnode";
    iModIntro;
    iPoseProof ("Hclose" $! (payload, count) with "[Hnode Hfree Hchain Hcredit]") as "Hnodes";
    [ rewrite /owned_node3; iFrame "Hfree Hchain"; iApply guarded_intro; iFrame
    | iEval (rewrite (list_insert_id _ _ _ Hpayload)) in "Hnodes"; iExact "Hnodes" ]
  | ].

Lemma Collector_root_candidate_proof (π : thread_id) :
  Collector_root_candidate_lemma π.
Proof.
  Collector_root_candidate_prelude.

  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.

  iRename select (owned_nodes3 _ _ _ _ _ _ _) into "Hnodes".
  iDestruct (owned_nodes3_update_payload π Node_sls Edge_sls vals locs nexts marks i node (payload, payload0)
    Hsource Hpayload with "Hnodes") as (ns m) "[[Hguard [Hfree Hchain]] Hclose]".
  apply_update updateable_strip_guards.
  1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    close_root_candidate node ns payload payload0 Hpayload.
    1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    close_root_candidate node ns payload payload0 Hpayload.
    1: rep <-! <3000 liRStep.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (unfold root_candidate;
    first [rewrite bool_decide_true; [reflexivity | cbn; lia]
          |rewrite bool_decide_false; [reflexivity | cbn; lia]]).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
