From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Node_scan_allocation.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Node_scan_allocation_proof (π : thread_id) :
  Node_scan_allocation_lemma π.
Proof.
  Node_scan_allocation_prelude.

  rep <-! liRStep; liShow.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
