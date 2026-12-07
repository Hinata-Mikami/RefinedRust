From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_template_Collector_mark_roots.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Lemma Collector_mark_roots_proof (π : thread_id) :
  Collector_mark_roots_lemma π.
Proof.
  Collector_mark_roots_prelude.
  1: rep <-! <3000 liRStep.
  rep liRStep.
  liInst Hevar_i 0%nat.
  liInst Hevar_current marks.
  have Hinitial : mark_roots_rel locs nexts marks (take 0 (root_scan locs vals)) marks by constructor.
  have Hinitial_head : allocation_head locs = allocation_head (drop 0 locs) by rewrite drop_0.
  1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    liInst Hevar_x current.
    have Hdone := allocation_cursor_done locs i Hnonnull Hindex ltac:(assumption).
    rewrite take_ge in Hprefix; last (rewrite (root_scan_length _ _ Hlen); lia).
    1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    have Hlookup : locs !! i = Some (allocation_head (drop i locs)).
    { apply allocation_cursor_live. assumption. }
    have Hi : (i < length locs)%nat by eauto using lookup_lt_Some.
    have Hpayload_i : vals !! i = Some ((vals !!! i).1, (vals !!! i).2).
    { rewrite -surjective_pairing. apply list_lookup_lookup_total_lt. lia. }
    have Hcandidate := root_scan_lookup locs vals i _ _ Hlookup Hpayload_i.
    have Hvalid_root := root_candidate_valid locs i _ ((vals !!! i).1, (vals !!! i).2) Hlookup.
    liInst Hevar_x1 vals.
    liInst Hevar_x2 locs.
    liInst Hevar_x0 nexts.
    liInst Hevar_x3 current.
    liInst Hevar_x4 i.
    liInst Hevar_x6 ((vals !!! i).1).
    liInst Hevar_x7 ((vals !!! i).2).
    1: rep <-! <3000 liRStep.
    1: rep liRStep; liShow.
    liInst Hevar_x1 vals.
    liInst Hevar_x2 locs.
    liInst Hevar_x0 nexts.
    liInst Hevar_x3 current.
    1: rep <-! <3000 liRStep.
    1: rep liRStep; liShow.
    liInst Hevar_i (S i).
    liInst Hevar_current x'.
    have Hprefix_next : mark_roots_rel locs nexts marks (take (S i) (root_scan locs vals)) x'.
    { eapply mark_roots_take_step; eassumption. }
    1: rep <-! <3000 liRStep.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
