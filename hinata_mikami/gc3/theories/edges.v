From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.gc3.theories Require Import graph.

Definition edge_head (entries : list edge_entry) : loc :=
  default NULL_loc (fst <$> (entries !! 0%nat)).

Lemma edge_head_drop entries i :
  edge_head (drop i entries) = default NULL_loc (fst <$> (entries !! i)).
Proof. by rewrite /edge_head lookup_drop Nat.add_0_r. Qed.

Lemma edge_cursor_live entries i :
  loc_a (edge_head (drop i entries)) ≠ 0 →
  ∃ target, entries !! i = Some (edge_head (drop i entries), target).
Proof.
  rewrite edge_head_drop. destruct (entries !! i) as [[cell target]|]; simpl; first eauto.
  done.
Qed.

Lemma edge_cursor_live_total entries i :
  loc_a (edge_head (drop i entries)) ≠ 0 →
  entries !! i = Some (edge_head (drop i entries), (entries !!! i).2).
Proof.
  intros [target Hentry]%edge_cursor_live. by rewrite list_lookup_total_alt Hentry.
Qed.

Lemma edge_cursor_done entries i :
  Forall (λ e : edge_entry, loc_a e.1 ≠ 0) entries →
  (i ≤ length entries)%nat → loc_a (edge_head (drop i entries)) = 0 →
  i = length entries.
Proof.
  rewrite edge_head_drop Forall_lookup. intros Hnonnull Hi Hz.
  destruct (entries !! i) as [[cell target]|] eqn:He.
  - exfalso. exact (Hnonnull _ _ He Hz).
  - apply Nat.le_antisymm; [exact Hi|by eapply lookup_ge_None_1].
Qed.

Section edges.
Context `{RRGS : !refinedrustGS Σ}.

Definition owned_edge (π : thread_id) (sl : struct_layout_spec) (cell target next : loc) : iProp Σ :=
  (⌜loc_a cell ≠ 0⌝ ∗
   guarded true
     (cell ◁ₗ[π, Owned] # -[#target; #next] @ (◁ struct_t sl +[alias_ptr_t; alias_ptr_t])) ∗
   freeable_nz cell (ly_size (use_layout_alg' sl)) 1 HeapAlloc)%I.

Definition owned_edges π sl (entries : list edge_entry) : iProp Σ :=
  [∗ list] i ↦ e ∈ entries, owned_edge π sl e.1 e.2 (edge_head (drop (S i) entries)).

Lemma owned_edges_cons π sl cell target tail :
  owned_edges π sl ((cell, target) :: tail) ⊣⊢
    owned_edge π sl cell target (edge_head tail) ∗ owned_edges π sl tail.
Proof. by rewrite /owned_edges big_sepL_cons /= drop_0. Qed.

Definition dead_edges (entries : list edge_entry) : iProp Σ :=
  [∗ list] e ∈ entries, alloc_dead e.1.

Lemma owned_edges_nonnull π sl entries :
  owned_edges π sl entries -∗ ⌜Forall (λ e : edge_entry, loc_a e.1 ≠ 0) entries⌝ ∗ owned_edges π sl entries.
Proof.
  induction entries as [|[cell target] entries IH].
  - iIntros "$". iPureIntro. constructor.
  - rewrite owned_edges_cons. iIntros "[Hcell Htail]".
  iDestruct (IH with "Htail") as "[%Hnonnull Htail]".
  iDestruct "Hcell" as "(%Hnz & Hcell & Hfree)".
  iFrame "Htail". iSplitR; first by iPureIntro; constructor.
  by iFrame.
Qed.

Lemma owned_edges_access π sl entries i cell target :
  entries !! i = Some (cell, target) →
  owned_edges π sl entries -∗
    owned_edge π sl cell target (edge_head (drop (S i) entries)) ∗
    (owned_edge π sl cell target (edge_head (drop (S i) entries)) -∗ owned_edges π sl entries).
Proof.
  intro H. rewrite /owned_edges.
  iIntros "Hedges". iApply (big_sepL_lookup_acc _ _ _ _ H with "Hedges").
Qed.

Lemma dead_edges_step entries i cell target :
  entries !! i = Some (cell, target) →
  dead_edges (take (S i) entries) ⊣⊢ dead_edges (take i entries) ∗ alloc_dead cell.
Proof.
  intros Hentry. by rewrite /dead_edges (take_S_r _ _ _ Hentry) big_sepL_app /= right_id.
Qed.

Lemma edge_layout_size_positive sls sl :
  ("target", PtrSynType) ∈ sls.(sls_fields) →
  struct_layout_spec_has_layout sls sl → (0 < ly_size sl)%nat.
Proof.
  intros Hmember Hsl.
  destruct (struct_layout_spec_has_layout_members sls sl _ _ Hsl Hmember)
    as (field_layout & Hfield & Hfield_layout).
  apply syn_type_has_layout_ptr_inv in Hfield_layout. subst field_layout.
  have Hin : ly_size void* ∈ ly_size <$> (sl_members sl).*2.
  { apply list_elem_of_fmap_2, (list_elem_of_fmap_2 snd _ (Some "target", void*)), Hfield. }
  pose proof (sum_list_with_in _ id _ Hin) as Hsize.
  change (8 ≤ sum_list (ly_size <$> (sl_members sl).*2))%nat in Hsize.
  change (0 < sum_list (ly_size <$> (sl_members sl).*2))%nat. lia.
Qed.
End edges.
