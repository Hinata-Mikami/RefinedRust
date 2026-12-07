From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_try_remove_root.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_try_remove_root_proof (π : thread_id) :
  Collector_try_remove_root_lemma π.
Proof.
  Collector_try_remove_root_prelude.

  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x5 i.
  liInst Hevar_x7 payload.
  liInst Hevar_x8 payload0.
  1: rep <-! <3000 liRStep.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
