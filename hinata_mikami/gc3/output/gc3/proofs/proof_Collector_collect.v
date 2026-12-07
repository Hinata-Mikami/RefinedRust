From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_collect.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_collect_proof (π : thread_id) :
  Collector_collect_lemma π.
Proof.
  Collector_collect_prelude.
  repeat lazymatch goal with
  | |- environments.envs_entails _ (typed_stmt _ _ _ _ _ _ _ _) => fail
  | _ => liRStep
  end.
  liShow.

  iRename select (collector ◁ₗ[_, Owned] _ @ _)%I into "Hcollector".
  apply_update updateable_add_fupd.
  iMod (ex_plain_t_destruct_owned with "Hcollector") as (r) "(Hinv & Hcollector)"; first done.
  iDestruct "Hinv" as "(%Hr & _ & _ & _ & _ & Hnodes & _ & _ & _)".
  subst r.
  iModIntro.

  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_x1 vals.
  liInst Hevar_x0 nexts.
  liInst Hevar_x3 marks.
  1: rep <-! <3000 liRStep.
  rep liRStep; liShow.
  liInst Hevar_x1 vals.
  liInst Hevar_x0 nexts.
  liInst Hevar_x3 x'.
  have Hno_null := no_null_member locs Hnot_null.
  have [Hclosed Hexact] := mark_roots_exact
    locs nexts (root_scan locs vals) marks x' Hnodup_locs Hno_null Hunmarked Htraversal.
  have Hcounted l : reachable_counted locs nexts vals l ↔ is_marked locs x' l.
  { rewrite -(root_scan_reachable locs nexts vals l Hno_null). apply Hexact. }
  have Halign := eq_trans Hlen_locs (eq_sym Hlen_nexts).
  have Hkept_edges := retained_edges_valid locs nexts x' Halign Hnext_valid Hclosed.
  have Hkept_reach := retained_reachability locs nexts vals x' Hlen_locs Halign Hnodup_locs Hcounted.
  1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (apply retained_length_eq; lia).
  all: try (eapply retained_edges_valid; [lia|assumption|assumption]).
  all: try (apply retained_NoDup; assumption).
  all: try (apply retained_Forall; assumption).
  all: try (rewrite /retained elem_of_reverse; apply Hcounted).
  all: try (eapply retained_reachability; [lia|lia|assumption|assumption]).
  all: try lia.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
