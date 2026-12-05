import LOEmb.Round16.Realizers

/-!
# Round 16, part 3: Lav-dec from Laver's Theorem 4.7 (report 22.13, 22.16, 22.17)

* `finSum_closed` (**22.13**): the instantiation of the kernel-checked Laver Thm 4.7
  (`Laver.finSumK_of_sigmaScattered`) with `rcode_bqo`.
* `laver_structure` (**Theorem 22.16**, labelled): a σ-scattered `Q`-type (`Q` bqo) is `≡` a
  finite sum `X₁ + ⋯ + Xₙ` of nonempty, additively indecomposable members of `𝒦(Q)`, each
  of type (1), (2), (2*) or (3) of Lemma 22.14; for scattered `Φ` only types (1), (2), (2*).
* `lav_dec` (**Theorem 22.16 / Corollary 22.17(a)**, unlabelled, all cardinalities): every
  σ-scattered linear order `L : Type u` is equimorphic to `Σₗ i : Fin n, X i` with every `X i`
  nonempty and indecomposable (`CutIndec`, equivalently `def:prelim:indec` with `B, C : Type u`,
  `cutIndec_iff_forall_emb_sum`); each `X i` is a singleton, `≡` a right-indecomposable order,
  `≡` a left-indecomposable order, or contains `ℚ`; if `L` is scattered, each `X i` is a
  singleton, right-indecomposable or left-indecomposable.
* `lav_dec_b` (**Corollary 22.17(b)**): a scattered indecomposable order with two distinct points
  is right- or left-indecomposable.
* `lav_dec_a_indec`, `lav_dec_b_indec`: the same for `Type` with the project's `LOEmb.Indec`.
-/

universe u w

namespace LOEmb.Round16

open Laver Laver.QLO LOEmb Cardinal

/-- **22.13.** Laver Thm 4.7, instantiated with the kernel-checked `rcode_bqo`. -/
theorem finSum_closed {Q : Type (max (u + 1) w)} [Preorder Q] (hQ : BQO Q)
    (Φ : QLO.{u} Q) (h : SigmaScattered Φ.carrier) : FinSumK Φ :=
  finSumK_of_sigmaScattered.{u, w} (fun hR => rcode_bqo hR) hQ Φ h

section Labelled

variable {Q : Type (max (u + 1) w)} [Preorder Q]

/-- The four nonempty cases of Lemma 22.14. -/
def LavType (X : QLO.{u} Q) : Prop :=
  (∃ q, LEquiv X (pt q)) ∨ (∃ κ, IsRSum κ X) ∨ (∃ κ, IsLSum κ X) ∨
    (IsShuffle X ∧ Emb ℚ X.carrier)

/-- **Theorem 22.16** (labelled form). -/
theorem laver_structure (hQ : BQO Q) (Φ : QLO.{u} Q) (h : SigmaScattered Φ.carrier) :
    ∃ l : List (QLO.{u} Q), LEquiv Φ (lsum l) ∧ ∀ X ∈ l,
      Nonempty X.carrier ∧ InK X ∧ CutAI X ∧ LavType X ∧
      (Scattered Φ.carrier →
        (∃ q, LEquiv X (pt q)) ∨ (∃ κ, IsRSum κ X) ∨ (∃ κ, IsLSum κ X)) := by
  obtain ⟨l₀, hl₀⟩ := finSum_closed.{u, w} hQ Φ h
  obtain ⟨l, hl, hmem⟩ := exists_lsum_nonempty (l₀.map RCode.real)
  refine ⟨l, hl₀.trans hl, fun X hX => ?_⟩
  obtain ⟨hX₀, hne⟩ := hmem X hX
  obtain ⟨R, -, rfl⟩ := List.mem_map.1 hX₀
  have hR := R.realizes
  have htype : LavType R.real := by
    rcases realizer_cases hR with h | h
    · exact absurd hne (not_nonempty_iff.2 h)
    · exact h
  refine ⟨hne, ⟨R.val, hR⟩, realizer_cutAI hR, htype, fun hs => ?_⟩
  rcases htype with h | h | h | ⟨-, hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd (hq.trans (emb_of_le _ _ ((le_lsum_of_mem hX).trans (hl₀.trans hl).2))) hs

end Labelled

/-! ## Unlabelled orders -/

/-- One-point label type in `Type (u+1)`, as required by `finSumK_of_sigmaScattered`. -/
abbrev Lab : Type (u + 1) := ULift.{u + 1} PUnit.{1}

theorem lab_bqo : BQO Lab.{u} := BQO.ulift (bqo_of_wellFoundedLT PUnit.{1})

theorem lab_le (a b : Lab.{u}) : a ≤ b := le_of_eq (Subsingleton.elim a b)

/-- An unlabelled order as a `Lab`-labelled order. -/
def triv (L : Type u) [LinearOrder L] : QLO.{u} Lab.{u} := QLO.ofLO L (fun _ => ULift.up PUnit.unit)

/-! ### `lem:prelim:nsa` consequences -/

/-- If `X` is scattered and indecomposable and `X ≡ W` with `W` right-indecomposable, then `X`
is right-indecomposable (proof of Cor. 22.17(b)). -/
theorem rightIndec_of_equi {X : Type u} {W : Type u} [LinearOrder X] [LinearOrder W]
    (hs : Scattered X) (hX : CutIndec X) (hW : RightIndec W) (e : Equi X W) : RightIndec X := by
  intro F hF ⟨p, hp⟩
  rcases hX (Set.Iio p) (IsLowerSet.Iio p) with h | h
  · exfalso
    have hWs : Scattered W := hs.of_emb e.2
    apply NSA.not_emb_sum_pt_of_rightIndec hWs hW
    exact (e.2.sum_mono_left.trans h.sum_mono_left).trans ((emb_Iio_pt p).trans e.1)
  · have hsub : ((Set.Iio p)ᶜ : Set X) ⊆ F := fun x hx => hF (not_lt.1 hx) hp
    exact h.trans (Emb.ofStrictMono (Set.inclusion hsub) (fun _ _ h => h))

/-- Mirror of `rightIndec_of_equi`. -/
theorem leftIndec_of_equi {X : Type u} {W : Type u} [LinearOrder X] [LinearOrder W]
    (hs : Scattered X) (hX : CutIndec X) (hW : LeftIndec W) (e : Equi X W) : LeftIndec X := by
  intro J hJ ⟨p, hp⟩
  rcases hX (Set.Iic p) (IsLowerSet.Iic p) with h | h
  · have hsub : (Set.Iic p : Set X) ⊆ J := fun x hx => hJ hx hp
    exact h.trans (Emb.ofStrictMono (Set.inclusion hsub) (fun _ _ h => h))
  · exfalso
    have hWs : Scattered W := hs.of_emb e.2
    apply NSA.not_emb_pt_sum_of_leftIndec hWs hW
    have h' : Emb X (Set.Ioi p) :=
      h.trans (Emb.ofStrictMono
        (fun x : ((Set.Iic p)ᶜ : Set X) => (⟨x.1, not_le.1 x.2⟩ : Set.Ioi p)) (fun _ _ h => h))
    exact (e.2.sum_mono_right.trans h'.sum_mono_right).trans ((emb_pt_Ioi p).trans e.1)

/-! ### Corollary 22.17 -/

private theorem subsingleton_of_le_pt {Y : QLO.{u} Lab.{u}} {q : Lab.{u}} (h : Y ≤ pt q) :
    Subsingleton Y.carrier := by
  obtain ⟨f, -⟩ := h
  exact ⟨fun a b => f.injective (Subsingleton.elim (α := PUnit.{u+1}) _ _)⟩

private theorem equi_sigma_ulift_fin {n : ℕ} (Y : Fin n → Type u) [∀ i, LinearOrder (Y i)] :
    Equi (Σₗ i : ULift.{u} (Fin n), Y i.down) (Σₗ i : Fin n, Y i) :=
  ⟨emb_sigma_reindex (A := Y) (ULift.orderIso.{u}).toOrderEmbedding,
    emb_sigma_reindex (A := fun j : ULift.{u} (Fin n) => Y j.down)
      (ULift.orderIso.{u}).symm.toOrderEmbedding⟩

/-- **Theorem 22.16 / Corollary 22.17(a)** (unlabelled, every cardinality). -/
theorem lav_dec (L : Type u) [LinearOrder L] (h : SigmaScattered L) :
    ∃ (n : ℕ) (X : Fin n → Type u) (_ : ∀ i, LinearOrder (X i)),
      Equi L (Σₗ i, X i) ∧ ∀ i, Nonempty (X i) ∧ CutIndec (X i) ∧
        (Subsingleton (X i) ∨
          (∃ (W : Type u) (_ : LinearOrder W), Equi (X i) W ∧ RightIndec W) ∨
          (∃ (W : Type u) (_ : LinearOrder W), Equi (X i) W ∧ LeftIndec W) ∨
          Emb ℚ (X i)) ∧
        (Scattered L → Subsingleton (X i) ∨ RightIndec (X i) ∨ LeftIndec (X i)) := by
  obtain ⟨l, hl, hprop⟩ := laver_structure.{u, 0} lab_bqo (triv L) h
  refine ⟨l.length, fun i => (l.get i).carrier, fun i => inferInstance, ?_, fun i => ?_⟩
  · have e1 : Equi L (Σₗ i : ULift.{u} (Fin l.length), (l.get i.down).carrier) :=
      ⟨emb_of_le _ _ (hl.1.trans (sum_ulift_fin_liso l).symm.le),
        emb_of_le _ _ ((sum_ulift_fin_liso l).le.trans hl.2)⟩
    exact e1.trans (equi_sigma_ulift_fin (fun i => (l.get i).carrier))
  · have hmem : l.get i ∈ l := List.get_mem l i
    obtain ⟨hne, -, hcut, htype, hscat⟩ := hprop _ hmem
    have hci : CutIndec (l.get i).carrier := cutIndec_of_cutAI hcut
    have hle : Emb (l.get i).carrier L := emb_of_le _ _ ((le_lsum_of_mem hmem).trans hl.2)
    refine ⟨hne, hci, ?_, fun hs => ?_⟩
    · rcases htype with ⟨q, hq⟩ | ⟨κ, hR⟩ | ⟨κ, hL⟩ | ⟨-, hq⟩
      · exact Or.inl (subsingleton_of_le_pt hq.1)
      · obtain ⟨W, hW, hWR⟩ := hR.exists_rightAI
        exact Or.inr (Or.inl ⟨W.carrier, inferInstance,
          ⟨emb_of_le _ _ hW.1, emb_of_le _ _ hW.2⟩, hWR.rightIndec⟩)
      · obtain ⟨W, hW, hWL⟩ := hL.exists_leftAI
        exact Or.inr (Or.inr (Or.inl ⟨W.carrier, inferInstance,
          ⟨emb_of_le _ _ hW.1, emb_of_le _ _ hW.2⟩, hWL.leftIndec⟩))
      · exact Or.inr (Or.inr (Or.inr hq))
    · have hsi : Scattered (l.get i).carrier := hs.of_emb hle
      rcases hscat hs with ⟨q, hq⟩ | ⟨κ, hR⟩ | ⟨κ, hL⟩
      · exact Or.inl (subsingleton_of_le_pt hq.1)
      · obtain ⟨W, hW, hWR⟩ := hR.exists_rightAI
        exact Or.inr (Or.inl (rightIndec_of_equi hsi hci hWR.rightIndec
          ⟨emb_of_le _ _ hW.1, emb_of_le _ _ hW.2⟩))
      · obtain ⟨W, hW, hWL⟩ := hL.exists_leftAI
        exact Or.inr (Or.inr (leftIndec_of_equi hsi hci hWL.leftIndec
          ⟨emb_of_le _ _ hW.1, emb_of_le _ _ hW.2⟩))

/-- **Corollary 22.17(a)** in the exact form of `thm:prelim:laver-dec`(a): every scattered
linear order is equimorphic to a finite sum of indecomposable orders (nonempty, and
`X ≤ B + C → X ≤ B ∨ X ≤ C` for all `B, C : Type u`). -/
theorem lav_dec_a (L : Type u) [LinearOrder L] (h : Scattered L) :
    ∃ (n : ℕ) (X : Fin n → Type u) (_ : ∀ i, LinearOrder (X i)),
      Equi L (Σₗ i, X i) ∧ ∀ i, Nonempty (X i) ∧
        ∀ (B C : Type u) [LinearOrder B] [LinearOrder C],
          Emb (X i) (B ⊕ₗ C) → Emb (X i) B ∨ Emb (X i) C := by
  obtain ⟨n, X, inst, e, hX⟩ := lav_dec L (Laver.Scattered.sigmaScattered h)
  exact ⟨n, X, inst, e, fun i => ⟨(hX i).1, cutIndec_iff_forall_emb_sum.1 (hX i).2.1⟩⟩

/-- **Corollary 22.17(a)** for `L : Type`, with the project's `LOEmb.Indec`. -/
theorem lav_dec_a_indec (L : Type) [LinearOrder L] (h : Scattered L) :
    ∃ (n : ℕ) (X : Fin n → Type) (_ : ∀ i, LinearOrder (X i)),
      Equi L (Σₗ i, X i) ∧ ∀ i, Nonempty (X i) ∧ Indec (X i) := by
  obtain ⟨n, X, inst, e, hX⟩ := lav_dec L (Laver.Scattered.sigmaScattered h)
  exact ⟨n, X, inst, e, fun i => ⟨(hX i).1, (hX i).2.1.indec⟩⟩

/-- **Corollary 22.17(b).** A scattered indecomposable linear order with two distinct points is
right- or left-indecomposable. -/
theorem lav_dec_b (X : Type u) [LinearOrder X] (hs : Scattered X) (hX : CutIndec X)
    (h2 : ∃ a b : X, a ≠ b) : RightIndec X ∨ LeftIndec X := by
  obtain ⟨l, hl, hprop⟩ :=
    laver_structure.{u, 0} lab_bqo (triv X) (Laver.Scattered.sigmaScattered hs)
  obtain ⟨a, b, hab⟩ := h2
  have hne : Nonempty (triv X).carrier := ⟨a⟩
  have hcut : CutAI (triv X) := (cutAI_iff_cutIndec lab_le).2 hX
  obtain ⟨Y, hY, hXY⟩ := hcut.exists_mem_le_of_le_lsum hne l hl.1
  have hYX : Y ≤ triv X := (le_lsum_of_mem hY).trans hl.2
  rcases (hprop Y hY).2.2.2.2 hs with ⟨q, hq⟩ | ⟨κ, hR⟩ | ⟨κ, hL⟩
  · exfalso
    obtain ⟨f, -⟩ := hXY.trans hq.1
    exact hab (f.injective (Subsingleton.elim (α := PUnit.{u+1}) _ _))
  · obtain ⟨W, hW, hWR⟩ := hR.exists_rightAI
    exact Or.inl (rightIndec_of_equi hs hX hWR.rightIndec
      ⟨emb_of_le _ _ (hXY.trans hW.1), emb_of_le _ _ (hW.2.trans hYX)⟩)
  · obtain ⟨W, hW, hWL⟩ := hL.exists_leftAI
    exact Or.inr (leftIndec_of_equi hs hX hWL.leftIndec
      ⟨emb_of_le _ _ (hXY.trans hW.1), emb_of_le _ _ (hW.2.trans hYX)⟩)

/-- **Corollary 22.17(b)** for `X : Type`, with the project's `LOEmb.Indec`. -/
theorem lav_dec_b_indec (X : Type) [LinearOrder X] (hs : Scattered X) (hX : Indec X)
    (h2 : ∃ a b : X, a ≠ b) : RightIndec X ∨ LeftIndec X :=
  lav_dec_b X hs (cutIndec_iff_indec.2 hX) h2

end LOEmb.Round16
