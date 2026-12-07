From radium Require Import lang notation.
From refinedrust Require Import typing.
From hinata_mikami.extra_proofs.gc Require Import heap_lemmas.
From hinata_mikami.gc3.theories Require Import graph edges.

Definition allocation_head (locs : list loc) : loc := default NULL_loc (locs !! 0%nat).
Definition allocation_next (locs : list loc) (i : nat) : loc := allocation_head (drop (S i) locs).

Lemma allocation_head_drop locs i :
  allocation_head (drop i locs) = default NULL_loc (locs !! i).
Proof. by rewrite /allocation_head lookup_drop Nat.add_0_r. Qed.

Lemma allocation_cursor_live locs i :
  loc_a (allocation_head (drop i locs)) ≠ 0 →
  locs !! i = Some (allocation_head (drop i locs)).
Proof. rewrite allocation_head_drop. by destruct (locs !! i). Qed.

Lemma allocation_cursor_done locs i :
  Forall (λ l, loc_a l ≠ 0) locs →
  (i ≤ length locs)%nat →
  loc_a (allocation_head (drop i locs)) = 0 →
  i = length locs.
Proof.
  rewrite allocation_head_drop Forall_lookup.
  intros Hnonnull Hi Hz. destruct (locs !! i) as [l|] eqn:Hl.
  - exfalso. exact (Hnonnull i l Hl Hz).
  - apply lookup_ge_None in Hl. lia.
Qed.

Section allocations.
Context `{RRGS : !refinedrustGS Σ}.

Definition owned_node3 (π : thread_id) (node_sls edge_sls : struct_layout_spec)
    (v : Z * Z) (l : loc) (ns : list edge_entry) (m : bool) (link : loc) : iProp Σ :=
  (guarded true (l ◁ₗ[π, Owned] # -[#(v.1); #(edge_head ns); #m; #(v.2); #link] @
    (◁ struct_t node_sls +[int i32; alias_ptr_t; bool_t; int usize; alias_ptr_t])) ∗
  (freeable_nz l (ly_size (use_layout_alg' node_sls)) 1 HeapAlloc ∗ owned_edges π edge_sls ns))%I.

(* Each allocation owns its storage and links to the next address in locs. *)
Definition owned_nodes3 (π : thread_id) (node_sls edge_sls : struct_layout_spec)
    (vals : list (Z * Z)) (locs : list loc) (nexts : list (list edge_entry)) (marks : list bool) : iProp Σ :=
  [∗ list] i ↦ v ∈ vals,
    ∃ (l : loc) (ns : list edge_entry) (m : bool),
      ⌜locs !! i = Some l⌝ ∗ ⌜nexts !! i = Some ns⌝ ∗ ⌜marks !! i = Some m⌝ ∗
      owned_node3 π node_sls edge_sls v l ns m (allocation_next locs i).

Lemma owned_nodes3_cons π sl esl v vals l locs n nexts m marks :
  owned_nodes3 π sl esl (v :: vals) (l :: locs) (n :: nexts) (m :: marks)
  ⊣⊢ owned_node3 π sl esl v l n m (allocation_head locs) ∗ owned_nodes3 π sl esl vals locs nexts marks.
Proof.
  rewrite /owned_nodes3 big_sepL_cons /allocation_next /=.
  iSplit.
  - iIntros "[(%l' & %n' & %m' & %Hl & %Hn & %Hm & Hnode) Htail]".
    simplify_eq. iFrame.
  - iIntros "[Hnode Htail]". by iFrame.
Qed.

(* A raw field access opens the struct ltype. Refold it before guarding it. *)
Lemma refold_counted_node π sl (p : Z * Z) l (ns : list edge_entry) (m : bool) (link : loc) :
  (l ◁ₗ[π, Owned] # -[#(p.1); #(edge_head ns); #m; #(p.2); #link] @
    StructLtype +[◁ int i32; ◁ alias_ptr_t; ◁ bool_t; ◁ int usize; ◁ alias_ptr_t] sl)
  ={lftE}=∗
  l ◁ₗ[π, Owned] # -[#(p.1); #(edge_head ns); #m; #(p.2); #link] @
    (◁ struct_t sl +[int i32; alias_ptr_t; bool_t; int usize; alias_ptr_t]).
Proof.
  iIntros "Hnode".
  iPoseProof (struct_t_unfold_2_owned
    +[int i32; alias_ptr_t; bool_t; int usize; alias_ptr_t] sl
    (# -[#(p.1); #(edge_head ns); #m; #(p.2); #link])%I) as "#Hfold".
  iMod ("Hfold" with "Hnode") as "$". done.
Qed.

Lemma prove_with_subtype_after_fupd E L step pm P A T :
  (|={lftE}=> P) ∗ T L [] A ⊢ prove_with_subtype E L step pm P A T.
Proof.
  rewrite /prove_with_subtype.
  iIntros "[HP HT]" (F Acc' Hmask Huser Hshr) "#CTX #HE HL HA".
  iMod (fupd_mask_mono with "HP") as "HP"; first done.
  iModIntro. iExists _, _, _. iFrame.
  iApply (maybe_logical_step_compose with "HA").
  iApply maybe_logical_step_intro. iIntros "($ & $)".
  destruct pm; eauto with iFrame.
Qed.

Lemma owned_nodes3_update π sl esl vals locs nexts marks i node :
  locs !! i = Some node → length vals = length locs →
  owned_nodes3 π sl esl vals locs nexts marks -∗
  ∃ v ns m,
    ⌜nexts !! i = Some ns⌝ ∗ ⌜marks !! i = Some m⌝ ∗ owned_node3 π sl esl v node ns m (allocation_next locs i) ∗
    (∀ ns' m', owned_node3 π sl esl v node ns' m' (allocation_next locs i) -∗
       owned_nodes3 π sl esl vals locs (<[i := ns']> nexts) (<[i := m']> marks)).
Proof.
  intros Hloc Hlen.
  have Hbound : (i < length vals)%nat by rewrite Hlen; eauto using lookup_lt_Some.
  destruct (lookup_lt_is_Some_2 vals i Hbound) as [v Hv].
  rewrite /owned_nodes3.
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

Lemma owned_nodes3_update_payload π sl esl vals locs nexts marks i l v :
  locs !! i = Some l → vals !! i = Some v →
  owned_nodes3 π sl esl vals locs nexts marks -∗
  ∃ ns m,
    owned_node3 π sl esl v l ns m (allocation_next locs i) ∗
    (∀ new_v, owned_node3 π sl esl new_v l ns m (allocation_next locs i) -∗
       owned_nodes3 π sl esl (<[i := new_v]> vals) locs nexts marks).
Proof.
  intros Hl Hv. rewrite /owned_nodes3.
  iIntros "Hnodes".
  iDestruct (big_sepL_insert_acc _ _ i v Hv with "Hnodes") as "[Hi Hclose]".
  iDestruct "Hi" as (l' ns m) "(%Hl' & %Hns & %Hm & Hnode)".
  have -> : l' = l by congruence.
  iExists ns, m. iFrame "Hnode".
  iIntros (new_v) "Hnode".
  iApply ("Hclose" $! new_v with "[Hnode]").
  iExists l, ns, m. by iFrame.
Qed.

Lemma owned_nodes3_access_edges π sl esl vals locs nexts marks i ns :
  (i < length vals)%nat → nexts !! i = Some ns →
  owned_nodes3 π sl esl vals locs nexts marks -∗
  owned_edges π esl ns ∗ (owned_edges π esl ns -∗ owned_nodes3 π sl esl vals locs nexts marks).
Proof.
  intros Hi Hns. unfold owned_nodes3.
  destruct (lookup_lt_is_Some_2 vals i Hi) as [v Hv].
  iIntros "Hnodes".
  iDestruct (big_sepL_lookup_acc _ _ _ _ Hv with "Hnodes") as "[Hi Hclose]".
  iDestruct "Hi" as (l n m) "(%Hl & %Hn & %Hm & Hnode)".
  have -> : n = ns by congruence.
  iEval (rewrite /owned_node3) in "Hnode".
  iDestruct "Hnode" as "(Hguard & Hfree & $)".
  iIntros "Hedges". iApply "Hclose". iExists l, ns, m.
  rewrite /owned_node3. by iFrame.
Qed.

Lemma owned_nodes3_fresh π (sl : struct_layout_spec) esl vals locs nexts marks node :
  length locs = length vals →
  (0 < ly_size (use_layout_alg' sl))%nat →
  freeable_nz node (ly_size (use_layout_alg' sl)) 1 HeapAlloc -∗
  owned_nodes3 π sl esl vals locs nexts marks -∗
  ⌜node ∉ locs⌝ ∗ freeable_nz node (ly_size (use_layout_alg' sl)) 1 HeapAlloc ∗
  owned_nodes3 π sl esl vals locs nexts marks.
Proof.
  intros Hlen Hsize. iIntros "Hfree Hnodes".
  destruct (decide (node ∈ locs)) as [Hin|Hfresh]; last by iFrame.
  iExFalso.
  apply list_elem_of_lookup_1 in Hin as [i Hi].
  iDestruct (owned_nodes3_update π sl esl vals locs nexts marks i node
    with "Hnodes") as (v ns m) "(_ & _ & [_ [Halloc _]] & _)"; [done|lia|].
  iDestruct (freeable_nz_full_ne node node (ly_size (use_layout_alg' sl))
    HeapAlloc HeapAlloc Hsize with "Hfree Halloc") as %Hne.
  done.
Qed.

Lemma value_layout_size_positive sls sl :
  ("value", IntSynType I32) ∈ sls.(sls_fields) →
  struct_layout_spec_has_layout sls sl → (0 < ly_size sl)%nat.
Proof.
  intros Hmember Hsl.
  destruct (struct_layout_spec_has_layout_members sls sl _ _ Hsl Hmember)
    as (field_layout & Hfield & Hfield_layout).
  apply syn_type_has_layout_int_inv in Hfield_layout. subst field_layout.
  have Hsize_member : ly_size (it_layout I32) ∈ ly_size <$> (sl_members sl).*2.
  {
    apply (list_elem_of_fmap_2 ly_size).
    apply (list_elem_of_fmap_2 snd (sl_members sl) (Some "value", it_layout I32)).
    exact Hfield.
  }
  pose proof (sum_list_with_in _ id _ Hsize_member) as Hsize.
  change (4 ≤ sum_list (ly_size <$> (sl_members sl).*2))%nat in Hsize.
  change (0 < sum_list (ly_size <$> (sl_members sl).*2))%nat. lia.
Qed.

End allocations.
