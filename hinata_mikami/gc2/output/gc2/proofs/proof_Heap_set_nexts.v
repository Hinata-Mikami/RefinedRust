From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc2.generated Require Import generated_template_Heap_set_nexts.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Heap_set_nexts_proof (π : thread_id) :
  Heap_set_nexts_lemma π.
Proof.
  Heap_set_nexts_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.

  iRename select (heap ◁ₗ[_, Owned] _ @ _)%I into "Hheap".
  apply_update updateable_add_fupd.
  iMod (ex_plain_t_destruct_owned with "Hheap") as (r) "(Hinv & Hheap)"; first done.
  iDestruct "Hinv" as "(%Hr & _ & _ & _ & _ & Hnodes & _ & _ & _)".
  subst r.
  iModIntro.
  iDestruct (owned_nodes2_update π Node_sls vals locs nexts marks i node
    with "Hnodes") as (node_value ns m) "(%Hnext & %Hmark & Hnode & Hclose)"; [done|lia|].
  iDestruct "Hnode" as "[Hguard Hfree]".
  apply_update updateable_strip_guards.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode".
  iAcquireCredits as "Hcredit".
  iPoseProof ("Hclose" $! (next_left, next_right) m
    with "[Hnode Hfree Hcredit]") as "Hnodes".
  { rewrite /owned_node2. iFrame "Hfree". iApply guarded_intro. iFrame. }
  iEval (rewrite (list_insert_id _ _ _ Hmark)) in "Hnodes".
  iApply prove_with_subtype_default.
  iSplitL "Hnodes"; first iExact "Hnodes".
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (rewrite length_insert; done).
  all: try (apply Forall_insert; [assumption|split; assumption]).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
