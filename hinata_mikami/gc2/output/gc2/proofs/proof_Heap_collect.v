From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc2.generated Require Import generated_template_Heap_collect.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Heap_collect_proof (π : thread_id) :
  Heap_collect_lemma π.
Proof.
  Heap_collect_prelude.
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
  iAssert (owned_nodes2 π Node_sls vals locs nexts marks)
    with "[Hnodes]" as "Hnodes".
  { iExact "Hnodes". }
  iModIntro.

  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_x1 vals.
  liInst Hevar_x2 locs.
  liInst Hevar_x0 nexts.
  liInst Hevar_x3 marks.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x1 vals.
  liInst Hevar_x0 nexts.
  liInst Hevar_x3 x'.
  have Hno_null := no_null_member locs Hnot_null.
  have [Hclosed Hexact] := mark_from2_exact
    locs nexts root marks x' Hnodup_locs Hno_null Hunmarked Htraversal.
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (eapply filtered_reachability; eassumption).
  all: try lia.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
