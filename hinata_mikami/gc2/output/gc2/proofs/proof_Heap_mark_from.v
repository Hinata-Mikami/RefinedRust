From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc2.generated Require Import generated_template_Heap_mark_from.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Heap_mark_from_proof (π : thread_id) :
  Heap_mark_from_lemma π.
Proof.
  Heap_mark_from_prelude.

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
      have [Hleft Hright] := target_from_lookup locs nexts i (x'0, x'1) Hvalid Hedges.
      liInst Hevar_x1 vals.
      liInst Hevar_x2 locs.
      liInst Hevar_x0 nexts.
      liInst Hevar_x3 (<[i := true]> marks).
      1: rep <-! <3000 liRStep.
      rep liRStep; liShow.
      liInst Hevar_x1 vals.
      liInst Hevar_x2 locs.
      liInst Hevar_x0 nexts.
      match goal with
      | H : mark_from2 locs nexts x'0 (<[i := true]> marks) ?ms |- _ =>
          liInst Hevar_x3 ms
      end.
      1: rep <-! <3000 liRStep.
      rep liRStep; liShow.
      match goal with
      | H : mark_from2 locs nexts x'1 _ ?ms |- _ =>
          liInst Hevar_x ms
      end.
      1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: eauto using mark_from2_null, mark_from2_visit.
  all: try (rewrite list_insert_id; eauto using mark_from2_seen).
  all: try (rewrite length_insert; done).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
