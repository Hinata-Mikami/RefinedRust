From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import gc_defs heap_lemmas.

Lemma list_fmap_prod_eta {A B} (xs : list (A * B)) :
  (λ p, (p.1, p.2)) <$> xs = xs.
Proof. induction xs as [|[x y] xs IH]; csimpl; congruence. Qed.

#[global] Hint Rewrite @list_fmap_prod_eta : lithium_rewrite.

Section heap.
Context `{RRGS : !refinedrustGS Σ}.

(* Node ownership does not depend on the changing position in the Vec. *)
Definition aligned_nodes2
    (vals : list Z) (locs : list loc) (nexts : list (loc * loc)) (marks : list bool)
    (Φ : Z → loc → (loc * loc) → bool → iProp Σ) : iProp Σ :=
  [∗ list] k ↦ v ∈ vals,
    ∃ (l : loc) (n : loc * loc) (m : bool),
      ⌜locs !! k = Some l⌝ ∗ ⌜nexts !! k = Some n⌝ ∗
      ⌜marks !! k = Some m⌝ ∗ Φ v l n m.

Definition owned_node2 (π : thread_id) (node_sls : struct_layout_spec)
    (v : Z) (l : loc) (ns : loc * loc) (m : bool) : iProp Σ :=
  (guarded true (l ◁ₗ[π, Owned] # -[#v; #(ns.1); #(ns.2); #m] @
    (◁ struct_t node_sls +[int i32; alias_ptr_t; alias_ptr_t; bool_t])) ∗
  freeable_nz l (ly_size (use_layout_alg' node_sls)) 1 HeapAlloc)%I.

Definition owned_nodes2 (π : thread_id) (node_sls : struct_layout_spec)
    vals locs nexts marks : iProp Σ :=
  aligned_nodes2 vals locs nexts marks (owned_node2 π node_sls).

Lemma owned_nodes2_update π sl vals locs nexts marks i node :
  locs !! i = Some node → length vals = length locs →
  owned_nodes2 π sl vals locs nexts marks -∗
  ∃ v ns m,
    ⌜nexts !! i = Some ns⌝ ∗ ⌜marks !! i = Some m⌝ ∗ owned_node2 π sl v node ns m ∗
    (∀ ns' m', owned_node2 π sl v node ns' m' -∗
       owned_nodes2 π sl vals locs (<[i := ns']> nexts) (<[i := m']> marks)).
Proof.
  intros Hloc Hlen.
  have Hbound : (i < length vals)%nat by rewrite Hlen; eauto using lookup_lt_Some.
  destruct (lookup_lt_is_Some_2 vals i Hbound) as [v Hv].
  rewrite /owned_nodes2 /aligned_nodes2.
  iIntros "Hnodes".
  iDestruct (big_sepL_lookup_acc_impl i v Hv with "Hnodes") as "[Hi Hclose]".
  iDestruct "Hi" as (l ns m) "(%Hl & %Hnext & %Hmark & Hnode)".
  have Heq : l = node by congruence.
  subst l.
  iExists v, ns, m. iFrame "Hnode".
  do 2 (iSplit; first done).
  iIntros (ns' m') "Hnode".
  iApply ("Hclose" with "[] [Hnode]").
  - iModIntro. iIntros (j w Hj Hneq) "Hj".
    rewrite !list_lookup_insert_ne; [iExact "Hj"|congruence..].
  - iExists node, ns', m'. iFrame.
    rewrite !list_lookup_insert_eq; [done|eauto using lookup_lt_Some..].
Qed.

Lemma aligned_nodes2_cons v vals l locs n nexts m marks Φ :
  aligned_nodes2 (v :: vals) (l :: locs) (n :: nexts) (m :: marks) Φ
  ⊣⊢ Φ v l n m ∗ aligned_nodes2 vals locs nexts marks Φ.
Proof.
  rewrite /aligned_nodes2 big_sepL_cons /=.
  iSplit.
  - iIntros "[(%l' & %n' & %m' & %Hl & %Hn & %Hm & Hnode) Htail]".
    simplify_eq. iFrame.
  - iIntros "[Hnode Htail]". by iFrame.
Qed.

Definition sweep_nodes2
    (cut : nat) (vals : list Z) (locs : list loc) (nexts : list (loc * loc))
    (orig_marks : list bool)
    (Φ : Z → loc → (loc * loc) → bool → iProp Σ) : iProp Σ :=
  aligned_nodes2
    (keep_marked_suffix cut vals orig_marks)
    (keep_marked_suffix cut locs orig_marks)
    (keep_marked_suffix cut nexts orig_marks)
    (sweep_marks cut orig_marks) Φ.

Lemma sweep_nodes2_cons cut v vals l locs n nexts m marks Φ :
  sweep_nodes2 (S cut) (v :: vals) (l :: locs) (n :: nexts)
    (m :: marks) Φ
  ⊣⊢ Φ v l n m ∗ sweep_nodes2 cut vals locs nexts marks Φ.
Proof.
  by rewrite /sweep_nodes2 /keep_marked_suffix /sweep_marks /= aligned_nodes2_cons.
Qed.

Lemma sweep_nodes2_zero_cons v vals l locs n nexts m marks Φ :
  sweep_nodes2 0 (v :: vals) (l :: locs) (n :: nexts) (m :: marks) Φ
  ⊣⊢ if m then Φ v l n false ∗ sweep_nodes2 0 vals locs nexts marks Φ
       else sweep_nodes2 0 vals locs nexts marks Φ.
Proof.
  destruct m; rewrite /sweep_nodes2 /keep_marked_suffix /sweep_marks /=;
    first by rewrite aligned_nodes2_cons.
  done.
Qed.

Lemma sweep_nodes2_init vals locs nexts marks Φ :
  length vals = length marks →
  length locs = length marks →
  length nexts = length marks →
  aligned_nodes2 vals locs nexts marks Φ -∗
  sweep_nodes2 (length marks) vals locs nexts marks Φ.
Proof.
  intros Hv Hl Hn. rewrite /sweep_nodes2 sweep_marks_length.
  rewrite -{1}Hv keep_marked_suffix_length.
  rewrite -{1}Hl keep_marked_suffix_length.
  rewrite -{1}Hn keep_marked_suffix_length. by iIntros "$".
Qed.

Lemma sweep_nodes2_step (cut : nat) vals locs nexts marks Φ :
  (0 < cut)%nat → (cut ≤ length marks)%nat →
  length vals = length marks →
  length locs = length marks →
  length nexts = length marks →
  sweep_nodes2 cut vals locs nexts marks Φ -∗
  ∃ (v : Z) (l : loc) (n : loc * loc) (m : bool),
    ⌜vals !! (cut - 1)%nat = Some v⌝ ∗
    ⌜locs !! (cut - 1)%nat = Some l⌝ ∗
    ⌜nexts !! (cut - 1)%nat = Some n⌝ ∗
    ⌜marks !! (cut - 1)%nat = Some m⌝ ∗ Φ v l n m ∗
    match m with
    | true => Φ v l n false -∗ sweep_nodes2 (cut - 1) vals locs nexts marks Φ
    | false => sweep_nodes2 (cut - 1) vals locs nexts marks Φ
    end.
Proof.
  revert vals locs nexts marks.
  induction cut as [|cut IH]; intros vals locs nexts marks Hpos Hcut Hv Hl Hn;
    first lia.
  replace (S cut - 1)%nat with cut by lia.
  destruct vals as [|v vals], locs as [|l locs], nexts as [|n nexts],
    marks as [|m marks]; simpl in Hv, Hl, Hn, Hcut; try lia.
  rewrite sweep_nodes2_cons.
  iIntros "[Hnode Htail]".
  destruct cut as [|cut].
  - iExists v, l, n, m. iFrame "Hnode".
    do 4 (iSplit; first done).
    destruct m; simpl; rewrite sweep_nodes2_zero_cons /=.
    + iIntros "Hreset". iFrame.
    + iExact "Htail".
  - iDestruct (IH vals locs nexts marks with "Htail")
      as (v' l' n' m') "(%Hv' & %Hl' & %Hn' & %Hm' & Hcurrent & Hclose)";
      try lia.
    replace (S cut - 1)%nat with cut in * by lia.
    iExists v', l', n', m'. iFrame "Hcurrent".
    do 4 (iSplit; first done).
    destruct m'; simpl.
    + iIntros "Hreset". rewrite sweep_nodes2_cons.
      iFrame "Hnode". by iApply "Hclose".
    + rewrite sweep_nodes2_cons. iFrame.
Qed.

Lemma sweep_nodes2_done vals locs nexts marks Φ :
  length vals = length marks →
  length locs = length marks →
  length nexts = length marks →
  sweep_nodes2 0 vals locs nexts marks Φ -∗
  aligned_nodes2 (keep_marked vals marks) (keep_marked locs marks)
    (keep_marked nexts marks)
    (replicate (length (keep_marked locs marks)) false) Φ.
Proof.
  intros Hv Hl Hn.
  rewrite /sweep_nodes2 !keep_marked_suffix_0 sweep_marks_0.
  rewrite (keep_marked_length_same_mask marks locs marks); [by iIntros "$"|lia].
Qed.

End heap.
