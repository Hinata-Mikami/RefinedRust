From radium Require Import lang notation.
From refinedrust Require Import typing shims.
From refinedrust.examples.gc3.generated Require Import generated_code_gc3 generated_specs_gc3 generated_template_Collector_change_root.

Set Default Proof Using "Type".

Section proof.
Context `{RRGS : !refinedrustGS Σ}.

Local Ltac close_root_change node ns new_payload Hchange :=
  rewrite Hchange;
  iRename select (node ◁ₗ[_, Owned] _ @ _)%I into "Hnode";
  iAcquireCredits as "Hcredit";
  iApply prove_with_subtype_after_fupd;
  iSplitL "Hclose Hnode Hfree Hchain Hcredit";
  [ iMod (refold_counted_node _ _ new_payload _ ns with "Hnode") as "Hnode";
    iModIntro;
    iApply ("Hclose" $! new_payload with "[Hnode Hfree Hchain Hcredit]");
    rewrite /owned_node3; iFrame "Hfree Hchain"; iApply guarded_intro; iFrame
  | ].

Local Ltac checked_count_in_bounds :=
  match goal with Hoverflow : ?n ∉ usize |- _ =>
    exfalso; apply Hoverflow; change (MinInt usize ≤ n ≤ MaxInt usize)%Z; lia
  end.

Lemma Collector_change_root_proof (π : thread_id) :
  Collector_change_root_lemma π.
Proof.
  Collector_change_root_prelude.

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
  iDestruct (owned_nodes3_update_payload π Node_sls Edge_sls vals locs nexts marks i node (payload, payload0)
    Hsource Hpayload with "Hnodes") as (ns m) "[[Hguard [Hfree Hchain]] Hclose]".
  apply_update updateable_strip_guards.
  have Hmax : MaxInt usize = 18446744073709551615 by rewrite MaxInt_eq.
  have Hmin : MinInt usize = 0 by rewrite MinInt_eq.
  1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    have Hchange : change_root_payload true (payload, 18446744073709551615) =
      (payload, 18446744073709551615).
    { rewrite /change_root_payload /can_change_root /= bool_decide_false; [done | lia]. }
    close_root_change node ns (payload, 18446744073709551615)%Z Hchange.
    1: rep <-! <3000 liRStep.
  - rep liRStep; liShow.
    + have Hchange : change_root_payload true (payload, payload0) =
        (payload, Z.succ payload0).
      { rewrite /change_root_payload /can_change_root /= bool_decide_true; [f_equal; lia | lia]. }
      close_root_change node ns (payload, Z.succ payload0) Hchange.
      1: rep <-! <3000 liRStep.
    + rep liRStep; try checked_count_in_bounds.
  - rep liRStep; liShow.
    + have Hchange : change_root_payload false (payload, 0) = (payload, 0).
      { reflexivity. }
      close_root_change node ns (payload, 0)%Z Hchange.
      1: rep <-! <3000 liRStep.
    + rep liRStep; liShow.
      * have Hchange : change_root_payload false (payload, payload0) =
          (payload, payload0 - 1).
        { rewrite /change_root_payload /can_change_root /= bool_decide_true; [done | lia]. }
        close_root_change node ns (payload, payload0 - 1)%Z Hchange.
        1: rep <-! <3000 liRStep.
      * rep liRStep; try checked_count_in_bounds.

  all: print_remaining_goal.
  Unshelve. all: sidecond_solver.
  Unshelve. all: sidecond_hammer.
  Unshelve. all: try (unfold can_change_root;
    first [rewrite bool_decide_true; [reflexivity | cbn; lia]
          |rewrite bool_decide_false; [reflexivity | cbn; lia]]).
  Unshelve. all: print_remaining_sidecond.
Qed.
End proof.
