From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_mark_from.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_mark_from_proof (π : thread_id) :
  Collector_mark_from_lemma π.
Proof.
  Collector_mark_from_prelude.

  1: rep <-! <3000 liRStep.
  - rep liRStep.
    liInst Hevar_x marks.
    have -> : root = NULL_loc by eauto using valid_target_null.
    1: rep <-! <3000 liRStep.
  - have Hmember : root ∈ locs by eauto using valid_target_member.
    destruct (list_elem_of_lookup_1 locs root Hmember) as [i Hi].
    rep liRStep.
    liInst Hevar_x1 vals.
    liInst Hevar_x2 locs.
    liInst Hevar_x0 nexts.
    liInst Hevar_x3 marks.
    liInst Hevar_x4 i.
    1: rep <-! <3000 liRStep.
    + rep liRStep.
      liInst Hevar_x (<[i := true]> marks).
      1: rep <-! <3000 liRStep.
    + rep liRStep; liShow.
      liInst Hevar_x1 vals.
      liInst Hevar_x2 locs.
      liInst Hevar_x0 nexts.
      liInst Hevar_x3 (<[i := true]> marks).
      liInst Hevar_x4 i.
      match goal with H : nexts !! i = Some ?chain |- _ => liInst Hevar_x5 chain end.
      1: rep <-! <3000 liRStep.
      rep liRStep; liShow.
      match goal with H : mark_walk locs nexts _ (<[i := true]> marks) ?ms |- _ => liInst Hevar_x ms end.
      1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (eapply mark_walk_visit; [eassumption.. | rewrite app_nil_r; assumption]).
  all: eauto using mark_walk_null, mark_walk_done.
  all: try (rewrite list_insert_id; eauto using mark_walk_seen, mark_walk_done).
  all: try (rewrite length_insert; done).
  Unshelve. all: try (rewrite -Hlen; eapply lookup_lt_Some; eassumption).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
