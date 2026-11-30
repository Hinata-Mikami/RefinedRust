From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc2.generated Require Import generated_code_gc2 generated_specs_gc2 generated_template_Node_write_edges.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Node_write_edges_proof (π : thread_id) :
  Node_write_edges_lemma π.
Proof.
  Node_write_edges_prelude.

  rep <-! liRStep; liShow.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
