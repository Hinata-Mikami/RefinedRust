From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_set_nexts.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_set_nexts_proof (π : thread_id) :
  Collector_set_nexts_lemma π.
Proof.
  Collector_set_nexts_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x5 i.
  liInst Hevar_x7 old.
  1: rep <-! <3000 liRStep.
  1: rep liRStep; liShow.
  liInst Hevar_x5 i.
  liInst Hevar_x7 ([] : list edge_entry).
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x5 i.
  liInst Hevar_x7 [(x', right_target)].
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (rewrite length_insert; done).
  all: try (apply Forall_insert; [assumption|split; assumption]).
  Unshelve. all: try (apply list_lookup_insert_eq; eauto using lookup_lt_Some).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
