From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_mark_children.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_mark_children_proof (π : thread_id) :
  Collector_mark_children_lemma π.
Proof.
  Collector_mark_children_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_j 0%nat.
  liInst Hevar_current marks.
  have Hstart : edge_head chain = edge_head (drop 0 chain) by rewrite drop_0.
  have Hinitial : mark_walk locs nexts (snd <$> take 0 chain) marks marks by constructor.
  1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    liInst Hevar_x current.
    have Hdone := edge_cursor_done chain j Hedge_live Hindex ltac:(assumption).
    rewrite take_ge in Hprefix; last lia.
    1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    have Hentry : chain !! j = Some (edge_head (drop j chain), (chain !!! j).2).
    { apply edge_cursor_live_total. assumption. }
    have Hnext_index : (S j ≤ length chain)%nat := lookup_lt_Some _ _ _ Hentry.
    have Htarget := target_from_edge_lookup locs nexts i chain j _ _ Hvalid Hedges Hentry.
    liInst Hevar_x1 vals.
    liInst Hevar_x2 locs.
    liInst Hevar_x0 nexts.
    liInst Hevar_x3 current.
    liInst Hevar_x4 i.
    liInst Hevar_x5 chain.
    liInst Hevar_x6 j.
    liInst Hevar_x8 ((chain !!! j).2).
    1: rep <-! <3000 liRStep.
    rep liRStep; liShow.
    liInst Hevar_x1 vals.
    liInst Hevar_x2 locs.
    liInst Hevar_x0 nexts.
    liInst Hevar_x3 current.
    1: rep <-! <3000 liRStep.
    rep liRStep; liShow.
    liInst Hevar_current x'.
    have Hprefix_next : mark_walk locs nexts (snd <$> take (S j) chain) marks x'.
    { eapply mark_edge_take_step; eassumption. }
    1: rep <-! <3000 liRStep.
  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try exact (lookup_lt_Some _ _ _ Hentry).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
