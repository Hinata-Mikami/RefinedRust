From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc2.generated Require Import generated_template_Heap_discover.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Heap_discover_proof (π : thread_id) :
  Heap_discover_lemma π.
Proof.
  Heap_discover_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.

  iRename select (owned_nodes2 _ _ _ _ _ _) into "Hnodes".
  iDestruct (owned_nodes2_update π Node_sls vals locs nexts marks i node
    with "Hnodes") as (node_value ns m) "(%Hnext & %Hmark & Hnode & Hclose)"; [done|lia|].
  destruct ns as [next_left next_right].
  iDestruct "Hnode" as "[Hguard Hfree]".
  apply_update updateable_strip_guards.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
  iAcquireCredits as "Hcredit".
  iPoseProof ("Hclose" $! (next_left, next_right) true
    with "[Hnode Hfree Hcredit]") as "Hnodes".
  { rewrite /owned_node2. iFrame "Hfree". iApply guarded_intro. iFrame. }
  iEval (rewrite (list_insert_id _ _ _ Hnext)) in "Hnodes".
  iApply prove_with_subtype_default.
  iSplitL "Hnodes"; first iExact "Hnodes".
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
