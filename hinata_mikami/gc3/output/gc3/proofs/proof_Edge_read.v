From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Edge_read.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Edge_read_proof (π : thread_id) :
  Edge_read_lemma π.
Proof.
  Edge_read_prelude.

  rep <-! liRStep; liShow.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
