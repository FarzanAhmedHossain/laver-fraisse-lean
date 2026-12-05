import LOEmb.Basic

/-!
# Elementary end facts: E1, E2, mirror E2 and right absorption (Lemma 14.2)

Report references: §10.3.1 (E1, E2, mirror E2, (B)), §9.1 (uses of E1/E2), §14.1 (Lemma 14.2).

* `splitEmb c : Iio c ⊕ₗ (Pt ⊕ₗ Ioi c) ↪o α` : cutting an order at a point.
* Abstract forms, for a left-indecomposable `C` without minimum (resp. right-indecomposable `Y`
  without maximum):
  - `E1_left`  : `Emb P (Q' ⊕ₗ C) → Emb (P ⊕ₗ Pt) (Q' ⊕ₗ C)`               (E1 (i))
  - `E1_right` : `Emb (Q' ⊕ₗ C) (P ⊕ₗ Pt) → Emb (Q' ⊕ₗ C) P`               (E1 (ii))
  - `E1_lt`    : `P < Q → P + 1 < Q` for `Q = Q' + C`                        (E1-closure)
  - `E2`       : `Emb (P ⊕ₗ Q) Y ↔ Emb (P ⊕ₗ Pt) Y ∧ Emb Q Y` for `Q` nonempty
  - `E2_mirror`: `Emb (S ⊕ₗ T) C ↔ Emb S C ∧ Emb (Pt ⊕ₗ T) C` for `S` nonempty
  - `right_absorb` (Lemma 14.2) : `Emb (Pt ⊕ₗ W) C ↔ Emb (C ⊕ₗ W) C`.
* Explicit R-sums / L-sums: `RSum A := Σₗ n : ℕ, A n`, `LSum A := Σₗ n : ℕᵒᵈ, A (ofDual n)`
  with nonempty blocks and regularity `∀ i N, ∃ j, N < j ∧ Emb (A i) (A j)`.
  We prove (B) (`rsum_rightIndec`, `lsum_leftIndec`), no max / no min, and then
  specialise all the above to them (`LSum.E1_left`, `LSum.E1_right`, `LSum.E1_lt`,
  `RSum.E2`, `LSum.E2_mirror`, `LSum.right_absorb`).
-/

universe u v w

namespace LOEmb

open Sum OrderDual

section Cut

variable {α : Type u} [LinearOrder α]

/-- Cutting `α` at the point `c`. -/
def splitEmb (c : α) : (Set.Iio c ⊕ₗ (Pt ⊕ₗ Set.Ioi c)) ↪o α :=
  OrderEmbedding.ofStrictMono
    (fun x => match ofLex x with
      | inl a => a.1
      | inr y => match ofLex y with
        | inl _ => c
        | inr b => b.1) <| by
    intro x y h
    rcases x with (a | ⟨_ | b⟩) <;> rcases y with (a' | ⟨_ | b'⟩)
    · have := Lex.inl_lt_inl_iff.1 h; exact this
    · exact a.2
    · exact a.2.trans b'.2
    · exact absurd h Lex.not_inr_lt_inl
    · exact absurd (Lex.inr_lt_inr_iff.1 h) (lt_irrefl _)
    · exact b'.2
    · exact absurd h Lex.not_inr_lt_inl
    · exact absurd (Lex.inr_lt_inr_iff.1 h) Lex.not_inr_lt_inl
    · have := Lex.inr_lt_inr_iff.1 (Lex.inr_lt_inr_iff.1 h); exact this

theorem emb_Iio_pt (c : α) : Emb (Set.Iio c ⊕ₗ Pt) α :=
  ⟨(sumLexMapEmb (OrderIso.refl _).toOrderEmbedding (inlEmb Pt (Set.Ioi c))).trans
    (splitEmb c)⟩

theorem emb_pt_Ioi (c : α) : Emb (Pt ⊕ₗ Set.Ioi c) α :=
  ⟨(inrEmb (Set.Iio c) _).trans (splitEmb c)⟩

theorem emb_Iio_Ioi (c : α) : Emb (Set.Iio c ⊕ₗ Set.Ioi c) α :=
  ⟨(sumLexMapEmb (OrderIso.refl _).toOrderEmbedding (inrEmb Pt (Set.Ioi c))).trans
    (splitEmb c)⟩

/-- Restricting an embedding of `β + 1` to `β` lands below the image of the point. -/
theorem emb_Iio_of_sum_pt {β : Type v} [LinearOrder β] (f : β ⊕ₗ Pt ↪o α) :
    Emb β (Set.Iio (f (toLex (inr ())))) :=
  Emb.ofStrictMono (fun b => ⟨f (toLex (inl b)), f.strictMono (Lex.inl_lt_inr _ _)⟩)
    fun _ _ h => f.strictMono (Lex.inl_strictMono h)

/-- Restricting an embedding of `1 + β` to `β` lands above the image of the point. -/
theorem emb_Ioi_of_pt_sum {β : Type v} [LinearOrder β] (f : Pt ⊕ₗ β ↪o α) :
    Emb β (Set.Ioi (f (toLex (inl ())))) :=
  Emb.ofStrictMono (fun b => ⟨f (toLex (inr b)), f.strictMono (Lex.inl_lt_inr _ _)⟩)
    fun _ _ h => f.strictMono (Lex.inr_strictMono h)

theorem LeftIndec.emb_Iio {C : Type u} [LinearOrder C] [NoMinOrder C] (hC : LeftIndec C)
    (c : C) : Emb C (Set.Iio c) :=
  hC _ (IsLowerSet.Iio c) (let ⟨d, hd⟩ := exists_lt c; ⟨d, hd⟩)

theorem RightIndec.emb_Ioi {C : Type u} [LinearOrder C] [NoMaxOrder C] (hC : RightIndec C)
    (c : C) : Emb C (Set.Ioi c) :=
  hC _ (IsUpperSet.Ioi c) (let ⟨d, hd⟩ := exists_gt c; ⟨d, hd⟩)

end Cut

/-! ## Abstract end facts -/

/-- Universe-polymorphic variant of `emb_of_forall_inl`. -/
theorem emb_of_forall_inl' {δ : Type u} {β : Type v} {γ : Type w} [LinearOrder δ]
    [LinearOrder β] [LinearOrder γ] (f : δ ↪o β ⊕ₗ γ) (hf : ∀ d, ∃ b, ofLex (f d) = inl b) :
    Emb δ β := by
  choose g hg using hf
  refine Emb.ofStrictMono g fun a a' h => ?_
  have := f.strictMono h
  rw [← toLex_ofLex (f a), ← toLex_ofLex (f a'), hg, hg] at this
  exact Lex.inl_lt_inl_iff.1 this

section Abstract

variable {P : Type u} {Q' : Type v} {C : Type w} [LinearOrder P] [LinearOrder Q'] [LinearOrder C]

/-- **E1 (i)**. If `C` is left-indecomposable, nonempty and without minimum, then
`P ≤ Q' + C` implies `P + 1 ≤ Q' + C`. -/
theorem E1_left [Nonempty C] [NoMinOrder C] (hC : LeftIndec C) (h : Emb P (Q' ⊕ₗ C)) :
    Emb (P ⊕ₗ Pt) (Q' ⊕ₗ C) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  have h1 : Emb (P ⊕ₗ Pt) ((Q' ⊕ₗ Set.Iio c) ⊕ₗ Pt) :=
    (h.trans ((Emb.refl Q').sum (hC.emb_Iio c))).sum_mono_left
  have h2 : Emb ((Q' ⊕ₗ Set.Iio c) ⊕ₗ Pt) (Q' ⊕ₗ C) :=
    equi_sum_assoc.1.trans ((emb_Iio_pt c).sum_mono_right)
  exact h1.trans h2

private theorem lt_top_inl {β : Type v} [LinearOrder β] {z : β ⊕ₗ Pt}
    (hz : z < toLex (inr ())) : ∃ b, ofLex z = inl b := by
  rcases z with b | u
  · exact ⟨b, rfl⟩
  · exact absurd (Lex.inr_lt_inr_iff.1 hz) (by simp)

/-- **E1 (ii)**. If `C` is left-indecomposable, nonempty and without minimum, then
`Q' + C ≤ P + 1` implies `Q' + C ≤ P`. -/
theorem E1_right [Nonempty C] [NoMinOrder C] (hC : LeftIndec C) (h : Emb (Q' ⊕ₗ C) (P ⊕ₗ Pt)) :
    Emb (Q' ⊕ₗ C) P := by
  obtain ⟨f⟩ := h
  by_cases hf : ∀ x, ∃ p, ofLex (f x) = inl p
  · exact emb_of_forall_inl' f hf
  push Not at hf
  obtain ⟨x, hx⟩ := hf
  have hx' : f x = toLex (inr ()) := by
    rcases hfx : ofLex (f x) with p | u
    · exact absurd hfx (hx p)
    · rw [← toLex_ofLex (f x), hfx]
  -- `x` is in the `C` part
  have hxC : ∃ c, x = toLex (inr c) := by
    rcases x with q | c
    · exfalso
      obtain ⟨c0⟩ := ‹Nonempty C›
      have := f.strictMono (Lex.inl_lt_inr q c0)
      rw [show f (toLex (inl q)) = toLex (inr ()) from hx'] at this
      rcases hz : ofLex (f (toLex (inr c0))) with p | u
      · rw [← toLex_ofLex (f (toLex (inr c0))), hz] at this
        exact Lex.not_inr_lt_inl this
      · rw [← toLex_ofLex (f (toLex (inr c0))), hz] at this
        exact absurd (Lex.inr_lt_inr_iff.1 this) (by simp)
    · exact ⟨c, rfl⟩
  obtain ⟨c, rfl⟩ := hxC
  -- embed `Q' + Iio c` into `P`
  let g : (Q' ⊕ₗ Set.Iio c) ↪o (Q' ⊕ₗ C) :=
    sumLexMapEmb (OrderIso.refl Q').toOrderEmbedding (OrderEmbedding.subtype _)
  have hg : ∀ y, g y < toLex (inr c) := by
    rintro (q | ⟨d, hd⟩)
    · exact Lex.inl_lt_inr _ _
    · exact Lex.inr_strictMono hd
  have h1 : Emb (Q' ⊕ₗ Set.Iio c) P :=
    emb_of_forall_inl' (g.trans f) fun y => lt_top_inl (hx' ▸ f.strictMono (hg y))
  exact ((Emb.refl Q').sum (hC.emb_Iio c)).trans h1

/-- **E1-closure**: for `Q = Q' + C` with `C` as above, `P < Q` implies `P + 1 < Q`. -/
theorem E1_lt [Nonempty C] [NoMinOrder C] (hC : LeftIndec C) (h : Emb P (Q' ⊕ₗ C))
    (h' : ¬ Emb (Q' ⊕ₗ C) P) : Emb (P ⊕ₗ Pt) (Q' ⊕ₗ C) ∧ ¬ Emb (Q' ⊕ₗ C) (P ⊕ₗ Pt) :=
  ⟨E1_left hC h, fun h'' => h' (E1_right hC h'')⟩

variable {Y : Type w} [LinearOrder Y]

/-- **E2**. If `Y` is right-indecomposable without maximum and `Q` is nonempty, then
`P + Q ≤ Y ↔ P + 1 ≤ Y ∧ Q ≤ Y`. -/
theorem E2 {Q : Type v} [LinearOrder Q] [Nonempty Q] [NoMaxOrder Y] (hY : RightIndec Y) :
    Emb (P ⊕ₗ Q) Y ↔ Emb (P ⊕ₗ Pt) Y ∧ Emb Q Y := by
  constructor
  · intro h
    exact ⟨((Emb.refl P).sum (emb_pt_iff.2 ‹_›)).trans h, emb_sum_right.trans h⟩
  · rintro ⟨⟨f⟩, hQ⟩
    have h1 := emb_Iio_of_sum_pt f
    have h2 := hQ.trans (hY.emb_Ioi (f (toLex (inr ()))))
    exact (h1.sum h2).trans (emb_Iio_Ioi _)

/-- **Mirror E2**. If `C` is left-indecomposable without minimum and `S` is nonempty, then
`S + T ≤ C ↔ S ≤ C ∧ 1 + T ≤ C`. -/
theorem E2_mirror {S : Type u} {T : Type v} [LinearOrder S] [LinearOrder T] [Nonempty S]
    [NoMinOrder C] (hC : LeftIndec C) :
    Emb (S ⊕ₗ T) C ↔ Emb S C ∧ Emb (Pt ⊕ₗ T) C := by
  constructor
  · intro h
    exact ⟨emb_sum_left.trans h, ((emb_pt_iff.2 ‹_›).sum (Emb.refl T)).trans h⟩
  · rintro ⟨hS, ⟨f⟩⟩
    have h1 := hS.trans (hC.emb_Iio (f (toLex (inl ()))))
    have h2 := emb_Ioi_of_pt_sum f
    exact (h1.sum h2).trans (emb_Iio_Ioi _)

/-- **Lemma 14.2 (right absorption)**, abstract form: for `C` nonempty, left-indecomposable
and without minimum, and any `W`, `1 + W ≤ C ↔ C + W ≤ C`.
(No hypothesis `W < C` is needed.) -/
theorem right_absorb {W : Type v} [LinearOrder W] [Nonempty C] [NoMinOrder C]
    (hC : LeftIndec C) : Emb (Pt ⊕ₗ W) C ↔ Emb (C ⊕ₗ W) C := by
  constructor
  · intro h
    exact (E2_mirror hC).2 ⟨Emb.refl C, h⟩
  · intro h
    exact ((emb_pt_iff.2 ‹_›).sum (Emb.refl W)).trans h

end Abstract

/-! ## Explicit R-sums and L-sums -/

/-- Regularity of a block sequence: every block embeds in blocks of arbitrarily large index. -/
def Regular (A : ℕ → Type u) [∀ n, LinearOrder (A n)] : Prop :=
  ∀ i N, ∃ j, N < j ∧ Emb (A i) (A j)

/-- The R-sum `A 0 + A 1 + A 2 + ⋯`. -/
abbrev RSum (A : ℕ → Type u) [∀ n, LinearOrder (A n)] : Type u := Σₗ n : ℕ, A n

/-- The L-sum `⋯ + A 2 + A 1 + A 0`. -/
abbrev LSum (A : ℕ → Type u) [∀ n, LinearOrder (A n)] : Type u := Σₗ n : ℕᵒᵈ, A (ofDual n)

section Explicit

variable {A : ℕ → Type u} [∀ n, LinearOrder (A n)]

/-- A strictly increasing sequence of indices `j k > N` with `A k ≤ A (j k)`. -/
private theorem regular_seq (hA : Regular A) (N : ℕ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ k, N < j k) ∧ ∀ k, Emb (A k) (A (j k)) := by
  choose J hJ1 hJ2 using hA
  let j : ℕ → ℕ := fun k => Nat.rec (J 0 N) (fun k jk => J (k + 1) jk) k
  have hs : ∀ k, j (k + 1) = J (k + 1) (j k) := fun _ => rfl
  have hmono : StrictMono j := strictMono_nat_of_lt_succ fun k => by rw [hs]; exact hJ1 _ _
  refine ⟨j, hmono, fun k => ?_, fun k => ?_⟩
  · exact (hJ1 0 N).trans_le (hmono.monotone (Nat.zero_le k))
  · cases k with
    | zero => exact hJ2 0 N
    | succ k => rw [hs]; exact hJ2 _ _

/-- **(B)** for R-sums: an R-sum embeds in each nonempty final segment. -/
theorem rsum_rightIndec [∀ n, Nonempty (A n)] (hA : Regular A) : RightIndec (RSum A) := by
  intro S hS ⟨x, hx⟩
  obtain ⟨j, hj, hN, hemb⟩ := regular_seq hA (ofLex x).1
  let g := fun k => (hemb k).some
  refine Emb.ofStrictMono (fun y => ⟨toLex (⟨j (ofLex y).1, g _ (ofLex y).2⟩ : Σ n, A n),
    hS (le_of_lt (Sigma.Lex.left _ _ (hN _))) hx⟩) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sigma.Lex.left _ _ (hj h)
  · exact Sigma.Lex.right _ _ ((g i).strictMono h)

/-- **Mirror (B)** for L-sums: an L-sum embeds in each nonempty initial segment. -/
theorem lsum_leftIndec [∀ n, Nonempty (A n)] (hA : Regular A) : LeftIndec (LSum A) := by
  intro S hS ⟨x, hx⟩
  obtain ⟨j, hj, hN, hemb⟩ := regular_seq hA (ofDual (ofLex x).1)
  let g := fun k => (hemb k).some
  refine Emb.ofStrictMono (fun y => ⟨toLex (⟨toDual (j (ofDual (ofLex y).1)),
    g _ (ofLex y).2⟩ : Σ n : ℕᵒᵈ, A (ofDual n)),
    hS (le_of_lt (Sigma.Lex.left _ _ (show toDual _ < (ofLex x).1 from hN _))) hx⟩) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sigma.Lex.left _ _ (show toDual _ < toDual _ from hj h)
  · exact Sigma.Lex.right _ _ ((g (ofDual i)).strictMono h)

instance rsum_nonempty [h : Nonempty (A 0)] : Nonempty (RSum A) :=
  ⟨toLex ⟨0, Classical.choice h⟩⟩

instance lsum_nonempty [h : Nonempty (A 0)] : Nonempty (LSum A) :=
  ⟨toLex ⟨toDual 0, Classical.choice h⟩⟩

instance rsum_noMaxOrder [∀ n, Nonempty (A n)] : NoMaxOrder (RSum A) :=
  ⟨fun x => ⟨toLex ⟨(ofLex x).1 + 1, Classical.arbitrary _⟩,
    Sigma.Lex.left _ _ (Nat.lt_succ_self _)⟩⟩

instance lsum_noMinOrder [∀ n, Nonempty (A n)] : NoMinOrder (LSum A) :=
  ⟨fun x => ⟨toLex ⟨toDual (ofDual (ofLex x).1 + 1), Classical.arbitrary _⟩,
    Sigma.Lex.left _ _ (show toDual _ < toDual _ from Nat.lt_succ_self _)⟩⟩

variable [∀ n, Nonempty (A n)] {P : Type v} {Q' : Type w} [LinearOrder P] [LinearOrder Q']

/-- **E1 (i)** for an explicit L-sum end: `P ≤ Q' + C → P + 1 ≤ Q' + C`. -/
theorem LSum.E1_left (hA : Regular A) (h : Emb P (Q' ⊕ₗ LSum A)) :
    Emb (P ⊕ₗ Pt) (Q' ⊕ₗ LSum A) := LOEmb.E1_left (lsum_leftIndec hA) h

/-- **E1 (ii)** for an explicit L-sum end: `Q' + C ≤ P + 1 → Q' + C ≤ P`. -/
theorem LSum.E1_right (hA : Regular A) (h : Emb (Q' ⊕ₗ LSum A) (P ⊕ₗ Pt)) :
    Emb (Q' ⊕ₗ LSum A) P := LOEmb.E1_right (lsum_leftIndec hA) h

/-- **E1-closure** for an explicit L-sum end. -/
theorem LSum.E1_lt (hA : Regular A) (h : Emb P (Q' ⊕ₗ LSum A)) (h' : ¬ Emb (Q' ⊕ₗ LSum A) P) :
    Emb (P ⊕ₗ Pt) (Q' ⊕ₗ LSum A) ∧ ¬ Emb (Q' ⊕ₗ LSum A) (P ⊕ₗ Pt) :=
  LOEmb.E1_lt (lsum_leftIndec hA) h h'

/-- **E2** for an explicit ω-indexed regular R-sum `Y` and nonempty `Q`. -/
theorem RSum.E2 (hA : Regular A) {Q : Type w} [LinearOrder Q] [Nonempty Q] :
    Emb (P ⊕ₗ Q) (RSum A) ↔ Emb (P ⊕ₗ Pt) (RSum A) ∧ Emb Q (RSum A) :=
  LOEmb.E2 (rsum_rightIndec hA)

/-- **Mirror E2** for an explicit L-sum. -/
theorem LSum.E2_mirror (hA : Regular A) {S : Type v} {T : Type w} [LinearOrder S]
    [LinearOrder T] [Nonempty S] :
    Emb (S ⊕ₗ T) (LSum A) ↔ Emb S (LSum A) ∧ Emb (Pt ⊕ₗ T) (LSum A) :=
  LOEmb.E2_mirror (lsum_leftIndec hA)

/-- **Lemma 14.2 (right absorption)** for an explicit `L_ω`-sum `C`:
`1 + W ≤ C ↔ C + W ≤ C`. -/
theorem LSum.right_absorb (hA : Regular A) {W : Type v} [LinearOrder W] :
    Emb (Unit ⊕ₗ W) (LSum A) ↔ Emb (LSum A ⊕ₗ W) (LSum A) :=
  LOEmb.right_absorb (lsum_leftIndec hA)

end Explicit

end LOEmb
