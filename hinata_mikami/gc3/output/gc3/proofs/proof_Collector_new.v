From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_new.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_new_proof (π : thread_id) :
  Collector_new_lemma π.
Proof.
  Collector_new_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  iApply prove_with_subtype_default.
  iSplitL ""; first by rewrite /owned_nodes3.
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try constructor.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
