import LOEmb.Round18.WordRigid

/-!
# Round 18: scattered-end cancellation (Theorem 24.12), (BR_ω) for σ-scattered pairs (24.14),
# and the generalized shift lemma (24.15)

* `scattered_end_cancel_F` (**24.13**): Theorem 24.12 for `x, y ∈ 𝔉` (`HasCIWord`).
* `scattered_end_cancel` (**Theorem 24.12**, ZFC, input Lean `lav_dec`): `y` σ-scattered and
  non-scattered, `s₁, s₂, t₁, t₂` scattered; `y ≤ x + t₁`, `y ≤ s₁ + x`, `x ≤ s₂ + y + t₂`
  imply `y ≤ x`.
* `BR_omega_sigma` (**Corollary 24.14**).
* `shift_scattered`, `shift_scattered_mirror` (**Corollary 24.15**).
-/

set_option linter.style.numericProjections false

universe u v w₁ w₂ w₃ w₄

namespace LOEmb.Round18

open LOEmb LOEmb.Round16 Sum

/-- **24.13 / Theorem 24.12 for `𝔉`** (ZFC). Let `x, y` be `≡` finite sums of CI orders, `y`
non-scattered, and `s₁, s₂, t₁, t₂` scattered. If `y ≤ x + t₁`, `y ≤ s₁ + x` and
`x ≤ s₂ + y + t₂`, then `y ≤ x`. -/
theorem scattered_end_cancel_F {Y : Type u} {X : Type v} {S₁ : Type w₁} {T₁ : Type w₂}
    {S₂ : Type w₃} {T₂ : Type w₄} [LinearOrder Y] [LinearOrder X] [LinearOrder S₁]
    [LinearOrder T₁] [LinearOrder S₂] [LinearOrder T₂]
    (hY : HasCIWord Y) (hX : HasCIWord X) (hYns : ¬ Scattered Y)
    (hS₁ : Scattered S₁) (hT₁ : Scattered T₁) (hS₂ : Scattered S₂) (hT₂ : Scattered T₂)
    (h₁ : Emb Y (X ⊕ₗ T₁)) (h₂ : Emb Y (S₁ ⊕ₗ X)) (h₃ : Emb X (S₂ ⊕ₗ (Y ⊕ₗ T₂))) :
    Emb Y X := by
  classical
  obtain ⟨Y0, _, I, _, _, p, hp, hci, eY, hmin⟩ := exists_minWord Y hY
  obtain ⟨X0, _, K, _, _, q, hq, hciq, eX⟩ := hX
  have h₁' : Emb Y0 (X0 ⊕ₗ T₁) := eY.1.trans (h₁.trans eX.2.sum_mono_left)
  have h₂' : Emb Y0 (S₁ ⊕ₗ X0) := eY.1.trans (h₂.trans eX.2.sum_mono_right)
  have h₃' : Emb X0 (S₂ ⊕ₗ (Y0 ⊕ₗ T₂)) :=
    eX.1.trans (h₃.trans eY.2.sum_mono_left.sum_mono_right)
  have hY0ns : ¬ Scattered Y0 := fun h => hYns (h.of_emb eY.2)
  -- the three valid maps
  let uS₁ : S₁ → Unit := fun _ => ()
  let uT₁ : T₁ → Unit := fun _ => ()
  let uS₂ : S₂ → Unit := fun _ => ()
  let uT₂ : T₂ → Unit := fun _ => ()
  have : Nonempty (K ⊕ₗ Unit) := ⟨toLex (inr ())⟩
  have : Nonempty (Unit ⊕ₗ K) := ⟨toLex (inl ())⟩
  have : Nonempty (Unit ⊕ₗ (I ⊕ₗ Unit)) := ⟨toLex (inl ())⟩
  let sα := lmap q uT₁
  let sβ := lmap uS₁ q
  let sδ := lmap uS₂ (lmap p uT₂)
  have hsα : Monotone sα := lmap_mono hq monotone_const
  have hsβ : Monotone sβ := lmap_mono monotone_const hq
  have hsδ : Monotone sδ := lmap_mono monotone_const (lmap_mono hp monotone_const)
  obtain ⟨α, hα⟩ := word_emb p hp hci sα hsα h₁'
  obtain ⟨β, hβ⟩ := word_emb p hp hci sβ hsβ h₂'
  obtain ⟨δ, hδ⟩ := word_emb q hq hciq sδ hsδ h₃'
  -- a non-scattered piece
  obtain ⟨j, hj⟩ : ∃ j, ¬ Scattered (p ⁻¹' {j}) := by
    by_contra hc
    push Not at hc
    exact hY0ns (scattered_of_partition p hp hc)
  -- the composites and Lemma 24.11
  let ι0 : I → Unit ⊕ₗ (I ⊕ₗ Unit) := fun i => toLex (inr (toLex (inl i)))
  have hG0 : Good p sδ ι0 := ((Good.base p).right hT₂).left hS₂
  have hι0 : StrictMono ι0 := fun a b h =>
    Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inl_lt_inl_iff.2 h)
  have hν₁ : Valid p (lmap sδ uT₁) (lmap δ id ∘ α) :=
    hα.comp hp hsα (hδ.sum (Valid.id uT₁))
  have hν₂ : Valid p (lmap uS₁ sδ) (lmap id δ ∘ β) :=
    hβ.comp hp hsβ ((Valid.id uS₁).sum hδ)
  obtain ⟨hν₁j, hν₁u⟩ := rigid_of_valid hp hci hmin
    (ι := fun i => toLex (inl (ι0 i))) (fun a b h => Sum.Lex.inl_lt_inl_iff.2 (hι0 h))
    (hG0.right hT₁) hν₁ hj
  obtain ⟨hν₂j, -⟩ := rigid_of_valid hp hci hmin
    (ι := fun i => toLex (inr (ι0 i))) (fun a b h => Sum.Lex.inr_lt_inr_iff.2 (hι0 h))
    (hG0.left hS₁) hν₂ hj
  -- the slots of `j`
  obtain ⟨ka, hka, hδka⟩ : ∃ ka, α j = toLex (inl ka) ∧ δ ka = ι0 j := by
    rcases lexSum_cases (α j) with ⟨ka, hka⟩ | ⟨b, hb⟩
    · refine ⟨ka, hka, ?_⟩
      have := hν₁j
      simp only [Function.comp_apply, hka, lmap_inl] at this
      exact Sum.inl_injective (toLex.injective this)
    · have := hν₁j
      simp only [Function.comp_apply, hb, lmap_inr] at this
      exact absurd (toLex.injective this) Sum.inr_ne_inl
  obtain ⟨kb, hkb, hδkb⟩ : ∃ kb, β j = toLex (inr kb) ∧ δ kb = ι0 j := by
    rcases lexSum_cases (β j) with ⟨a, ha⟩ | ⟨kb, hkb⟩
    · have := hν₂j
      simp only [Function.comp_apply, ha, lmap_inl] at this
      exact absurd (toLex.injective this) Sum.inl_ne_inr
    · refine ⟨kb, hkb, ?_⟩
      have := hν₂j
      simp only [Function.comp_apply, hkb, lmap_inr] at this
      exact Sum.inr_injective (toLex.injective this)
  -- gluing: the pieces before `j` follow `α`, the others follow `β`
  have key₁ : ∀ i, i < j → ∃ ki, α i = toLex (inl ki) ∧ ki < kb := by
    intro i hij
    have hle : α i ≤ α j := hα.1 hij.le
    rcases lexSum_cases (α i) with ⟨ki, hki⟩ | ⟨b, hb⟩
    · refine ⟨ki, hki, ?_⟩
      have hki_ka : ki ≤ ka := by
        rw [hki, hka] at hle; exact Sum.Lex.inl_le_inl_iff.1 hle
      by_contra hc
      push Not at hc
      have h1 : δ ki = ι0 j :=
        le_antisymm (hδka ▸ hδ.1 hki_ka) (hδkb ▸ hδ.1 hc)
      have h2 : (lmap δ id ∘ α) i = toLex (inl (ι0 j)) := by
        simp only [Function.comp_apply, hki, lmap_inl, h1]
      exact hij.ne (hν₁u i h2)
    · rw [hb, hka] at hle
      exact absurd hle Sum.Lex.not_inr_le_inl
  have key₂ : ∀ i, j ≤ i → ∃ ki, β i = toLex (inr ki) ∧ kb ≤ ki := by
    intro i hji
    have hle : β j ≤ β i := hβ.1 hji
    rcases lexSum_cases (β i) with ⟨a, ha⟩ | ⟨ki, hki⟩
    · rw [hkb, ha] at hle
      exact absurd hle Sum.Lex.not_inr_le_inl
    · refine ⟨ki, hki, ?_⟩
      rw [hkb, hki] at hle
      exact Sum.Lex.inr_le_inr_iff.1 hle
  let g : I → K := fun i =>
    if h : i < j then (key₁ i h).choose else (key₂ i (not_lt.1 h)).choose
  have g_lt : ∀ i (h : i < j), α i = toLex (inl (g i)) ∧ g i < kb := by
    intro i h
    have := (key₁ i h).choose_spec
    simp only [g, dite_eq_left h]
    exact this
  have g_ge : ∀ i (h : ¬ i < j), β i = toLex (inr (g i)) ∧ kb ≤ g i := by
    intro i h
    have := (key₂ i (not_lt.1 h)).choose_spec
    simp only [g, dite_eq_right h]
    exact this
  have hg : Monotone g := by
    intro a b hab
    by_cases hb : b < j
    · have ha : a < j := lt_of_le_of_lt hab hb
      have hle := hα.1 hab
      rw [(g_lt a ha).1, (g_lt b hb).1] at hle
      exact Sum.Lex.inl_le_inl_iff.1 hle
    · by_cases ha : a < j
      · exact ((g_lt a ha).2.trans_le (g_ge b hb).2).le
      · have hle := hβ.1 hab
        rw [(g_ge a ha).1, (g_ge b hb).1] at hle
        exact Sum.Lex.inr_le_inr_iff.1 hle
  have e0 : Emb Y0 X0 := by
    refine emb_of_fibres (g ∘ p) q hq (hg.comp hp) (fun k => ?_)
    by_cases hk : k < kb
    · have hsub : (g ∘ p) ⁻¹' {k} ⊆ p ⁻¹' (α ⁻¹' {toLex (inl k)}) := by
        intro y hy
        have hy' : g (p y) = k := hy
        by_cases h : p y < j
        · show α (p y) = toLex (inl k)
          rw [(g_lt _ h).1, hy']
        · exact absurd (hy' ▸ (g_ge _ h).2) (not_le.2 hk)
      exact (emb_of_subset hsub).trans ((hα.2 _).trans (emb_fib_inl q uT₁ k))
    · have hsub : (g ∘ p) ⁻¹' {k} ⊆ p ⁻¹' (β ⁻¹' {toLex (inr k)}) := by
        intro y hy
        have hy' : g (p y) = k := hy
        by_cases h : p y < j
        · exact absurd (hy' ▸ (g_lt _ h).2) hk
        · show β (p y) = toLex (inr k)
          rw [(g_ge _ h).1, hy']
      exact (emb_of_subset hsub).trans ((hβ.2 _).trans (emb_fib_inr uS₁ q k))
  exact eY.2.trans (e0.trans eX.1)

/-- **Theorem 24.12** (scattered-end cancellation; ZFC; input Lean `lav_dec`). Let `y` be
σ-scattered and non-scattered and `s₁, s₂, t₁, t₂` scattered (possibly empty). If
`y ≤ x + t₁`, `y ≤ s₁ + x` and `x ≤ s₂ + y + t₂`, then `y ≤ x`. -/
theorem scattered_end_cancel {Y : Type u} {X : Type v} {S₁ : Type w₁} {T₁ : Type w₂}
    {S₂ : Type w₃} {T₂ : Type w₄} [LinearOrder Y] [LinearOrder X] [LinearOrder S₁]
    [LinearOrder T₁] [LinearOrder S₂] [LinearOrder T₂]
    (hY : Laver.SigmaScattered Y) (hYns : ¬ Scattered Y)
    (hS₁ : Scattered S₁) (hT₁ : Scattered T₁) (hS₂ : Scattered S₂) (hT₂ : Scattered T₂)
    (h₁ : Emb Y (X ⊕ₗ T₁)) (h₂ : Emb Y (S₁ ⊕ₗ X)) (h₃ : Emb X (S₂ ⊕ₗ (Y ⊕ₗ T₂))) :
    Emb Y X := by
  have hX : Laver.SigmaScattered X :=
    Laver.SigmaScattered.of_emb h₃ (sigmaScattered_sum (Laver.Scattered.sigmaScattered hS₂)
      (sigmaScattered_sum hY (Laver.Scattered.sigmaScattered hT₂)))
  exact scattered_end_cancel_F (hasCIWord_of_sigmaScattered hY) (hasCIWord_of_sigmaScattered hX)
    hYns hS₁ hT₁ hS₂ hT₂ h₁ h₂ h₃

/-- **Corollary 24.14** ((BR_ω) for σ-scattered pairs; ZFC). Let `x, y` be non-scattered, one
of them σ-scattered, and `s, s', t, t'` scattered. If `y ≤ x + t`, `x ≤ y + t'`, `y ≤ s + x`
and `x ≤ s' + y`, then `x ≡ y`. -/
theorem BR_omega_sigma {X : Type u} {Y : Type v} {S : Type w₁} {S' : Type w₂} {T : Type w₃}
    {T' : Type w₄} [LinearOrder X] [LinearOrder Y] [LinearOrder S] [LinearOrder S']
    [LinearOrder T] [LinearOrder T'] (hX : ¬ Scattered X) (hY : ¬ Scattered Y)
    (hσ : Laver.SigmaScattered X ∨ Laver.SigmaScattered Y)
    (hS : Scattered S) (hS' : Scattered S') (hT : Scattered T) (hT' : Scattered T')
    (h₁ : Emb Y (X ⊕ₗ T)) (h₂ : Emb X (Y ⊕ₗ T')) (h₃ : Emb Y (S ⊕ₗ X))
    (h₄ : Emb X (S' ⊕ₗ Y)) : Equi X Y := by
  have hσX : Laver.SigmaScattered X ∧ Laver.SigmaScattered Y := by
    rcases hσ with h | h
    · exact ⟨h, Laver.SigmaScattered.of_emb h₁
        (sigmaScattered_sum h (Laver.Scattered.sigmaScattered hT))⟩
    · exact ⟨Laver.SigmaScattered.of_emb h₂
        (sigmaScattered_sum h (Laver.Scattered.sigmaScattered hT')), h⟩
  have h0 : Scattered (Fin 0) := Laver.scattered_of_finite
  refine ⟨?_, ?_⟩
  · exact scattered_end_cancel (T₂ := Fin 0) hσX.1 hX hS' hT' hS h0 h₂ h₄
      (h₃.trans (emb_sum_left.sum_mono_right))
  · exact scattered_end_cancel (T₂ := Fin 0) hσX.2 hY hS hT hS' h0 h₁ h₃
      (h₄.trans (emb_sum_left.sum_mono_right))

/-- **Corollary 24.15** (ZFC). Let `y` be σ-scattered and non-scattered and `s, t` scattered.
If `y + t ≤ s + y` then `y + t ≤ y`. -/
theorem shift_scattered {Y : Type u} {S : Type v} {T : Type w₁} [LinearOrder Y] [LinearOrder S]
    [LinearOrder T] (hY : Laver.SigmaScattered Y) (hYns : ¬ Scattered Y) (hS : Scattered S)
    (hT : Scattered T) (h : Emb (Y ⊕ₗ T) (S ⊕ₗ Y)) : Emb (Y ⊕ₗ T) Y := by
  have h0 : Scattered (Fin 0) := Laver.scattered_of_finite
  refine scattered_end_cancel (S₂ := Fin 0) (T₂ := Fin 0)
    (sigmaScattered_sum hY (Laver.Scattered.sigmaScattered hT))
    (fun h' => hYns (h'.of_emb emb_sum_left)) hS hT h0 h0 (Emb.refl _) h ?_
  exact (emb_sum_left.trans emb_sum_left).trans emb_sum_right

/-- **Corollary 24.15, mirror** (ZFC). If `s + y ≤ y + t` then `s + y ≤ y`. -/
theorem shift_scattered_mirror {Y : Type u} {S : Type v} {T : Type w₁} [LinearOrder Y]
    [LinearOrder S] [LinearOrder T] (hY : Laver.SigmaScattered Y) (hYns : ¬ Scattered Y)
    (hS : Scattered S) (hT : Scattered T) (h : Emb (S ⊕ₗ Y) (Y ⊕ₗ T)) : Emb (S ⊕ₗ Y) Y := by
  have hd : Emb (Yᵒᵈ ⊕ₗ Sᵒᵈ) (Tᵒᵈ ⊕ₗ Yᵒᵈ) :=
    equi_sum_dual.2.trans (h.dual.trans equi_sum_dual.1)
  have := shift_scattered hY.dual (fun h' => hYns (scattered_dual_iff.1 h'))
    (scattered_dual_iff.2 hT) (scattered_dual_iff.2 hS) hd
  exact emb_dual_iff.1 (equi_sum_dual.1.trans this)

end LOEmb.Round18
