import LOEmb.Round18.Bracket
import LOEmb.Round18.WordRigid

/-!
# Round 19: the `SimR → Emb` bridge, cancellable and pinned types (report 25.18–25.22, 25.24,
# 25.27; 24.16–24.17 made unconditional up to (S))

Imports only `Round18/Bracket` and `Round18/WordRigid` (the lake trace of a module importing both
`Bracket` and `WordThmA` overflows the stack; see the report of this round).

* `one_sided_cancel` (**Theorem 25.18**, ZFC): `y ∈ 𝔉` non-scattered, `x` arbitrary,
  `s₁, t₁, s₂, t₂` scattered, `y ≤ x + t₁`, `y ≤ s₁ + x`, `x ≤ s₂ + y + t₂` ⇒ `y ≤ x`.
* `Cancellable`, `cancellable_of_inF`, `Cancellable.eq` (**25.19**).
* `brOmegaSigma` (**bridge**): the hypothesis `BRomegaSigma` of `Round18/Bracket` holds;
  hence `fix_iff_sim_of_sigma'`, `fix_iff_caps_of_sigma'`, `BR.fix_sigma'`, `fix_sigma_of_cone'`,
  `fix_sigma_iff_caps'`, `BR.not_sigma_of_moved'`, `eq_refl_of_BR_ns'` (24.16, 24.17 (a)–(d))
  relative to (S) (and (BR_ω^ns) in (d)) only.
* `BR.fix_cancellable`, `BR.fixesOrdinals`, `BR.fix_inF`, `BR.not_cancellable_of_moved`,
  `BR.not_inF_of_moved`, `fix_cancellable_of_cone`, `fix_inF_of_cone` (**25.20 (a)–(d)**).
* `fix_iff_sim_of_cancellable`, `fix_iff_caps_of_cancellable` (**25.21**).
* `Pk.fix_cancellable` (**25.22**, relative to the explicit hypotheses of 23.38 (ii), (iii)).
* `PinnedBy`, `pinned_cancel`, `Pinned`, `Pinned.cancellable` (**25.24**).
* `Residual`, `BR.residual_of_moved`, `eq_refl_of_BR_of_residual_cancellable`,
  `eq_refl_of_BR_of_residual_BRomega`, `BR_iff_eq_refl_of_residual` (**25.27**).
-/

set_option linter.style.numericProjections false

universe u v w₁ w₂ w₃ w₄

namespace LOEmb.Round19

open LOEmb LOEmb.Round14 LOEmb.Round15 LOEmb.Round17 LOEmb.Round18 Sum Ordinal Cardinal

/-! ### Bridge: brackets as embeddings -/

theorem emb_of_le_padd_phi {x y : LOP.{u}} {γ : Ordinal.{u}} (h : x ≤ padd y (phi γ)) :
    Emb x.rep (y.rep ⊕ₗ γ.ToType) := by
  rw [padd_phi] at h
  exact (LOP.le_mk_iff _).1 h

theorem emb_of_le_padd_psi {x y : LOP.{u}} {δ : Ordinal.{u}} (h : x ≤ padd (psi δ) y) :
    Emb x.rep ((δ.ToType)ᵒᵈ ⊕ₗ y.rep) := by
  rw [psi, padd_mk_left] at h
  exact (LOP.le_mk_iff _).1 h

theorem le_padd_phi_of_emb {x y : LOP.{u}} {γ : Ordinal.{u}}
    (h : Emb x.rep (y.rep ⊕ₗ γ.ToType)) : x ≤ padd y (phi γ) := by
  rw [padd_phi]; exact (LOP.le_mk_iff _).2 h

theorem le_padd_psi_of_emb {x y : LOP.{u}} {δ : Ordinal.{u}}
    (h : Emb x.rep ((δ.ToType)ᵒᵈ ⊕ₗ y.rep)) : x ≤ padd (psi δ) y := by
  rw [psi, padd_mk_left]; exact (LOP.le_mk_iff _).2 h

theorem scattered_ord (γ : Ordinal.{u}) : Scattered γ.ToType := Laver.scattered_of_wellFoundedLT

theorem scattered_ord_dual (γ : Ordinal.{u}) : Scattered (γ.ToType)ᵒᵈ :=
  Laver.scattered_of_wellFoundedGT

theorem eq_of_equi_rep {x y : LOP.{u}} (h : Equi x.rep y.rep) : x = y := by
  rw [← LOP.mk_rep x, ← LOP.mk_rep y]; exact LOP.mk_eq_mk h.1 h.2

/-! ### Theorem 25.18: one-sided cancellation -/

/-- **Theorem 25.18** (one-sided cancellation; ZFC). Let `y ∈ 𝔉` (`HasCIWord`) be
non-scattered, `x` **any** order and `s₁, t₁, s₂, t₂` scattered. If `y ≤ x + t₁`, `y ≤ s₁ + x`
and `x ≤ s₂ + y + t₂`, then `y ≤ x`. (As 24.13, but the CI-word for `x` is replaced by the
partition of `x` induced by the embedding `x ≤ s₂ + y + t₂`.) -/
theorem one_sided_cancel {Y : Type u} {X : Type v} {S₁ : Type w₁} {T₁ : Type w₂}
    {S₂ : Type w₃} {T₂ : Type w₄} [LinearOrder Y] [LinearOrder X] [LinearOrder S₁]
    [LinearOrder T₁] [LinearOrder S₂] [LinearOrder T₂]
    (hY : HasCIWord Y) (hYns : ¬ Scattered Y)
    (hS₁ : Scattered S₁) (hT₁ : Scattered T₁) (hS₂ : Scattered S₂) (hT₂ : Scattered T₂)
    (h₁ : Emb Y (X ⊕ₗ T₁)) (h₂ : Emb Y (S₁ ⊕ₗ X)) (h₃ : Emb X (S₂ ⊕ₗ (Y ⊕ₗ T₂))) :
    Emb Y X := by
  classical
  obtain ⟨Y0, _, I, _, _, p, hp, hci, eY, hmin⟩ := exists_minWord Y hY
  have h₁' : Emb Y0 (X ⊕ₗ T₁) := eY.1.trans h₁
  have h₂' : Emb Y0 (S₁ ⊕ₗ X) := eY.1.trans h₂
  have h₃' : Emb X (S₂ ⊕ₗ (Y0 ⊕ₗ T₂)) :=
    h₃.trans eY.2.sum_mono_left.sum_mono_right
  have hY0ns : ¬ Scattered Y0 := fun h => hYns (h.of_emb eY.2)
  -- the three valid maps
  let uS₁ : S₁ → Unit := fun _ => ()
  let uT₁ : T₁ → Unit := fun _ => ()
  let uS₂ : S₂ → Unit := fun _ => ()
  let uT₂ : T₂ → Unit := fun _ => ()
  let K : Type := Unit ⊕ₗ (I ⊕ₗ Unit)
  have : Nonempty (K ⊕ₗ Unit) := ⟨toLex (inr ())⟩
  have : Nonempty (Unit ⊕ₗ K) := ⟨toLex (inl ())⟩
  have : Nonempty (Unit ⊕ₗ (I ⊕ₗ Unit)) := ⟨toLex (inl ())⟩
  let sδ : (S₂ ⊕ₗ (Y0 ⊕ₗ T₂)) → K := lmap uS₂ (lmap p uT₂)
  have hsδ : Monotone sδ := lmap_mono monotone_const (lmap_mono hp monotone_const)
  -- the partition of `X` induced by `h₃'` (no CI needed for `X`)
  let gX := h₃'.some
  let q : X → K := sδ ∘ gX
  have hq : Monotone q := hsδ.comp gX.monotone
  let δ : K → K := id
  have hδ : Valid q sδ δ := by
    refine ⟨monotone_id, fun k => Emb.ofStrictMono (fun x => ⟨gX x.1, x.2⟩) ?_⟩
    intro a b h
    exact gX.strictMono h
  let sα := lmap q uT₁
  let sβ := lmap uS₁ q
  have hsα : Monotone sα := lmap_mono hq monotone_const
  have hsβ : Monotone sβ := lmap_mono monotone_const hq
  obtain ⟨α, hα⟩ := word_emb p hp hci sα hsα h₁'
  obtain ⟨β, hβ⟩ := word_emb p hp hci sβ hsβ h₂'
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
  have e0 : Emb Y0 X := by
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
  exact eY.2.trans e0


/-! ### Cancellable classes (25.19) and `𝔉` at the level of classes -/

/-- The class `y` lies in `𝔉` (is `≡` a finite sum of CI orders). -/
def InF (y : LOP.{u}) : Prop := HasCIWord y.rep

theorem inF_mk {L : Type u} [LinearOrder L] : InF (LOP.mk L) ↔ HasCIWord L :=
  ⟨fun h => h.of_equi (equi_rep_mk L), fun h => h.of_equi (equi_rep_mk L).symm⟩

/-- σ-scattered classes lie in `𝔉` (Lean `lav_dec`). -/
theorem inF_of_sigmaScat {y : LOP.{u}} (h : y.SigmaScat) : InF y :=
  hasCIWord_of_sigmaScattered h

/-- **Definition 25.19.** `y` is *cancellable* (`y ∈ 𝒞`): `y` is not scattered and for all `x`
and ordinals `γ, γ', δ`: `y ≤ x + γ`, `y ≤ δ* + x`, `x ≤ y + γ'` imply `y ≤ x`. -/
def Cancellable (y : LOP.{u}) : Prop :=
  ¬ Scattered y.rep ∧ ∀ (x : LOP.{u}) (γ γ' δ : Ordinal.{u}),
    y ≤ padd x (phi γ) → y ≤ padd (psi δ) x → x ≤ padd y (phi γ') → y ≤ x

/-- **Corollary 25.19, first bullet** (ZFC; from 25.18). Every non-scattered member of `𝔉` is
cancellable. -/
theorem cancellable_of_inF {y : LOP.{u}} (hF : InF y) (hns : ¬ Scattered y.rep) :
    Cancellable y := by
  refine ⟨hns, fun x γ γ' δ h₁ h₂ h₃ => (LOP.le_iff _ _).2 ?_⟩
  have h0 : Scattered (Fin 0) := Laver.scattered_of_finite
  exact one_sided_cancel (S₂ := Fin 0) hF hns (scattered_ord_dual δ) (scattered_ord γ) h0
    (scattered_ord γ') (emb_of_le_padd_phi h₁) (emb_of_le_padd_psi h₂)
    ((emb_of_le_padd_phi h₃).trans emb_sum_right)

/-- Non-scattered σ-scattered classes are cancellable. -/
theorem cancellable_of_sigmaScat {y : LOP.{u}} (hσ : y.SigmaScat) (hns : ¬ Scattered y.rep) :
    Cancellable y :=
  cancellable_of_inF (inF_of_sigmaScat hσ) hns

/-- A cancellable `y` lies below every `x` with `x ∼_R y` and `x ∼_L y`. -/
theorem Cancellable.le_of_sim {y x : LOP.{u}} (hy : Cancellable y) (hR : SimR x y)
    (hL : SimL x y) : y ≤ x := by
  obtain ⟨⟨γ', h₃⟩, ⟨γ, h₁⟩⟩ := hR
  obtain ⟨-, ⟨δ, h₂⟩⟩ := hL
  exact hy.2 x γ γ' δ h₁ h₂ h₃

/-- **Corollary 25.19, second bullet** (ZFC). If `x, y ∈ 𝒞` satisfy the four hypotheses of
(BR_ω) (with arbitrary ordinals in place of `ω`), then `x = y`. -/
theorem Cancellable.eq {x y : LOP.{u}} (hx : Cancellable x) (hy : Cancellable y)
    {γ₁ γ₂ δ₁ δ₂ : Ordinal.{u}}
    (h₁ : y ≤ padd x (phi γ₁)) (h₂ : x ≤ padd y (phi γ₂)) (h₃ : y ≤ padd (psi δ₁) x)
    (h₄ : x ≤ padd (psi δ₂) y) : x = y :=
  le_antisymm (hx.2 y γ₂ γ₁ δ₂ h₂ h₄ h₁) (hy.2 x γ₁ γ₂ δ₁ h₁ h₃ h₂)

/-- (BR_ω) holds for pairs of cancellable classes. -/
theorem Cancellable.eq_omega {x y : LOP.{u}} (hx : Cancellable x) (hy : Cancellable y)
    (h₁ : y ≤ padd x (phi ω)) (h₂ : x ≤ padd y (phi ω)) (h₃ : y ≤ padd (psi ω) x)
    (h₄ : x ≤ padd (psi ω) y) : x = y :=
  hx.eq hy h₁ h₂ h₃ h₄

/-! ### The bridge: `BRomegaSigma` holds; 24.16 and 24.17 relative to (S) only -/

/-- **The bridge.** `BRomegaSigma` (the "in particular" form of 24.14 in `Round18/Bracket`)
holds. Proved here from 25.18 (`one_sided_cancel`), which subsumes 24.12/24.14
(`BR_omega_sigma`); this avoids importing `WordThmA` next to `Bracket`. -/
theorem brOmegaSigma : BRomegaSigma.{u} := by
  intro x y hσ hx hy ⟨⟨γ₁, h₁⟩, ⟨γ₂, h₂⟩⟩ ⟨⟨δ₁, h₃⟩, ⟨δ₂, h₄⟩⟩
  have hσy : y.SigmaScat := LOP.sigmaScat_of_le h₂ (sigmaScat_padd hσ (sigmaScat_phi _))
  exact (cancellable_of_sigmaScat hσ hx).eq (cancellable_of_sigmaScat hσy hy) h₂ h₁ h₄ h₃

/-! ### 24.16 and 24.17, now relative to (S) only -/

/-- **24.16, first equivalence** (relative to (S) only). -/
theorem fix_iff_sim_of_sigma' {f : LOP.{u} ≃o LOP.{u}} (hS : ScatRigid f) {x : LOP.{u}}
    (hσ : x.SigmaScat) : f x = x ↔ SimR (f x) x ∧ SimL (f x) x :=
  fix_iff_sim_of_sigma hS brOmegaSigma hσ

/-- **24.16, second equivalence** (normalized `f`, relative to (S) only). -/
theorem fix_iff_caps_of_sigma' {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    (hS : ScatRigid f) {x : LOP.{u}} (hσ : x.SigmaScat)
    {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ.IsRegular) (hxκ : #x.rep < κ)
    (hxμ : #x.rep < μ) :
    f x = x ↔ f (padd x (phi κ.ord)) = padd x (phi κ.ord) ∧
      f (padd (psi μ.ord) x) = padd (psi μ.ord) x :=
  fix_iff_caps_of_sigma hf hS brOmegaSigma hσ hκ hμ hxκ hxμ

/-- **24.17 (a)** (relative to (S) only). -/
theorem BR.fix_sigma' {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f) {x : LOP.{u}}
    (hσ : x.SigmaScat) : f x = x :=
  BR.fix_sigma hBR hS brOmegaSigma hσ

/-- **24.17 (a), cone form** (relative to (S) only). -/
theorem fix_sigma_of_cone' {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (hS : ScatRigid f)
    (c : LOP.{u}) (hR : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP)
    (hL : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) {x : LOP.{u}} (hσ : x.SigmaScat) :
    f x = x :=
  fix_sigma_of_cone hf hS brOmegaSigma c hR hL hσ

/-- **24.17 (b)** (relative to (S) only). -/
theorem fix_sigma_iff_caps' {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    (hS : ScatRigid f) :
    (∀ x : LOP.{u}, x.SigmaScat → f x = x) ↔
      ∀ x : LOP.{u}, x.SigmaScat → ∀ κ μ : Cardinal.{u}, κ.IsRegular → μ.IsRegular →
        #x.rep < κ → #x.rep < μ →
        f (padd x (phi κ.ord)) = padd x (phi κ.ord) ∧
          f (padd (psi μ.ord) x) = padd (psi μ.ord) x :=
  fix_sigma_iff_caps hf hS brOmegaSigma

/-- **24.17 (c)** (relative to (S) only). -/
theorem BR.not_sigma_of_moved' {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    {x : LOP.{u}} (hx : f x ≠ x) : ¬ x.SigmaScat ∧ ¬ (f x).SigmaScat :=
  BR.not_sigma_of_moved hBR hS brOmegaSigma hx

/-- **24.17 (d)** (relative to (S) and (BR_ω^ns) only). -/
theorem eq_refl_of_BR_ns' {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    (hns : BRomegaNS.{u}) : f = OrderIso.refl _ :=
  eq_refl_of_BR_ns hBR hS brOmegaSigma hns

/-! ### Theorem 25.20: bracket-rigid automorphisms fix `𝒞` -/

/-- **Theorem 25.20 (a)** (GBC; neither normalization nor (S)). A bracket-rigid `f` fixes every
cancellable class. -/
theorem BR.fix_cancellable {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) {y : LOP.{u}}
    (hy : Cancellable y) : f y = y := by
  refine le_antisymm ?_ ?_
  · -- `y ≤ f⁻¹ y`
    have hR := (BR.symm hBR).1.residue_omega y
    have hL := (BR.symm hBR).2.residue_omega y
    have h := hy.2 (f.symm y) ω ω ω hR.2 hL.2 hR.1
    have := f.monotone h
    rwa [OrderIso.apply_symm_apply] at this
  · have hR := hBR.1.residue_omega y
    have hL := hBR.2.residue_omega y
    exact hy.2 (f y) ω ω ω hR.2 hL.2 hR.1

/-- `[ω*] ≰ [ω] + γ`. -/
theorem not_psi_omega_le_padd_phi (γ : Ordinal.{u}) : ¬ psi ω ≤ padd (phi.{u} ω) (phi γ) := by
  intro h
  rw [psi, padd_phi, LOP.mk_le_mk] at h
  have : WellFoundedLT (phi.{u} ω).rep :=
    Round15.wellFoundedLT_of_emb ((LOP.le_mk_iff (L := (ω : Ordinal.{u}).ToType) (phi ω)).1 le_rfl)
  have h1 : WellFoundedLT ((ω : Ordinal.{u}).ToType)ᵒᵈ := Round15.wellFoundedLT_of_emb h
  have h2 : WellFoundedGT ((ω : Ordinal.{u}).ToType) := h1
  have e : Emb (ULift.{u} ℕ) (ω : Ordinal.{u}).ToType := by
    have := (phi_omega.{u}).ge
    rw [phi, LOP.mk_le_mk] at this
    exact this
  exact Round15.not_wellFoundedGT_ulift_nat (Round15.wellFoundedGT_of_emb e)

/-- **Theorem 25.20 (b), first part.** A bracket-rigid automorphism is normalized. -/
theorem BR.fixesOrdinals {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) : FixesOrdinals f := by
  rcases map_omega f with h | h
  · exact fixesOrdinals_of_fix_omega f h
  · exfalso
    obtain ⟨γ, hγ⟩ := (hBR.1 (phi ω)).1
    rw [h] at hγ
    exact not_psi_omega_le_padd_phi γ hγ

/-- **Theorem 25.20 (b), second part.** Under (S), a bracket-rigid `f` fixes every class in
`𝔉`. -/
theorem BR.fix_inF {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f) {y : LOP.{u}}
    (hF : InF y) : f y = y := by
  by_cases hs : Scattered y.rep
  · exact hS y hs
  · exact BR.fix_cancellable hBR (cancellable_of_inF hF hs)

/-- **Theorem 25.20 (c)** (no (S)). If a bracket-rigid `f` moves `x`, then neither `x` nor
`f x` is cancellable. -/
theorem BR.not_cancellable_of_moved {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) {x : LOP.{u}}
    (hx : f x ≠ x) : ¬ Cancellable x ∧ ¬ Cancellable (f x) := by
  refine ⟨fun h => hx (BR.fix_cancellable hBR h), fun h => hx ?_⟩
  have := BR.fix_cancellable (BR.symm hBR) h
  rw [OrderIso.symm_apply_apply] at this
  exact this.symm

/-- **Theorem 25.20 (c)**, with (S): moved classes and their images are outside `𝔉`. -/
theorem BR.not_inF_of_moved {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    {x : LOP.{u}} (hx : f x ≠ x) : ¬ InF x ∧ ¬ InF (f x) := by
  refine ⟨fun h => hx (BR.fix_inF hBR hS h), fun h => hx ?_⟩
  have := BR.fix_inF (BR.symm hBR) hS.symm h
  rw [OrderIso.symm_apply_apply] at this
  exact this.symm

/-- **Theorem 25.20 (d).** A normalized `f` fixing every `w + ℚ` and `ℚ + w` above some `c`
fixes every cancellable class. -/
theorem fix_cancellable_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hR : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP)
    (hL : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) {y : LOP.{u}} (hy : Cancellable y) :
    f y = y :=
  BR.fix_cancellable (BR_of_cone hf c hR hL) hy

/-- **Theorem 25.20 (d)**, with (S): such `f` fixes every class in `𝔉`. -/
theorem fix_inF_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (hS : ScatRigid f)
    (c : LOP.{u}) (hR : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP)
    (hL : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) {y : LOP.{u}} (hy : InF y) :
    f y = y :=
  BR.fix_inF (BR_of_cone hf c hR hL) hS hy

/-! ### Theorem 25.21 -/

/-- If `f` is normalized and `f y ∼_R y`, `f y ∼_L y`, then also `f⁻¹ y ∼_R y` and
`f⁻¹ y ∼_L y` (via 22.49 and its mirror). -/
theorem sim_symm_of_sim {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {y : LOP.{u}}
    (hR : SimR (f y) y) (hL : SimL (f y) y) : SimR (f.symm y) y ∧ SimL (f.symm y) y := by
  obtain ⟨κ, hκ, hlt⟩ := exists_regular_gt y
  have hx := not_phi_le_of_card_lt hlt
  have hx' := not_psi_le_of_card_lt hlt
  have h1 := (fix_cap_iff_simR hf hκ hx).2 hR
  have h2 := (fix_cap_iff_simL hf hκ hx').2 hL
  refine ⟨(fix_cap_iff_simR hf.symm hκ hx).1 ?_, (fix_cap_iff_simL hf.symm hκ hx').1 ?_⟩
  · rw [OrderIso.symm_apply_eq]; exact h1.symm
  · rw [OrderIso.symm_apply_eq]; exact h2.symm

/-- **Theorem 25.21, first equivalence** (GBC; normalized `f`, no (S)). For cancellable `y`:
`f y = y ↔ f y ∼_R y ∧ f y ∼_L y`. -/
theorem fix_iff_sim_of_cancellable {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    {y : LOP.{u}} (hy : Cancellable y) : f y = y ↔ SimR (f y) y ∧ SimL (f y) y := by
  constructor
  · intro h; rw [h]; exact ⟨simR_refl y, simL_refl y⟩
  · rintro ⟨hR, hL⟩
    obtain ⟨hR', hL'⟩ := sim_symm_of_sim hf hR hL
    refine le_antisymm ?_ (hy.le_of_sim hR hL)
    have := f.monotone (hy.le_of_sim hR' hL')
    rwa [OrderIso.apply_symm_apply] at this

/-- **Theorem 25.21** (GBC, `Pnorm`; extends 24.16 to `𝒞` without (S)). For normalized `f`,
cancellable `y` and regular `κ, μ > |y|`:
`f y = y ↔ f(y + κ) = y + κ ∧ f(μ* + y) = μ* + y`. -/
theorem fix_iff_caps_of_cancellable {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    {y : LOP.{u}} (hy : Cancellable y) {κ μ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hμ : μ.IsRegular) (hyκ : #y.rep < κ) (hyμ : #y.rep < μ) :
    f y = y ↔ f (padd y (phi κ.ord)) = padd y (phi κ.ord) ∧
      f (padd (psi μ.ord) y) = padd (psi μ.ord) y := by
  rw [fix_iff_sim_of_cancellable hf hy, fix_cap_iff_simR hf hκ (not_phi_le_of_card_lt hyκ),
    fix_cap_iff_simL hf hμ (not_psi_le_of_card_lt hyμ)]

/-! ### Proposition 25.22 (`P_κ`, κ regular uncountable) -/

theorem Pk.FixesCapL.symm {κ : Cardinal.{u}} {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCapL κ f) :
    Pk.FixesCapL κ f.symm := fun p hp => (f.symm_apply_eq).2 (hf p hp).symm

/-- Mirror of `Pk.adm_map`: `κ* ≰ x` is preserved by `f` fixing `[κ*]`. -/
theorem Pk.adm_map_L {κ : Cardinal.{u}} {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCapL κ f) {x : Pk κ}
    (hx : ¬ psi κ.ord ≤ x.1) : ¬ psi κ.ord ≤ (f x).1 := by
  intro h
  let K : Pk κ := ⟨psi κ.ord, by rw [← rev_phi, cardP_rev, card_phi, Cardinal.card_ord]⟩
  have hK : f.symm K = K := Pk.FixesCapL.symm hf K (Or.inl rfl)
  have : f.symm K ≤ f.symm (f x) := f.symm.monotone (show K ≤ f x from h)
  rw [hK, OrderIso.symm_apply_apply] at this
  exact hx this

/-- **Proposition 25.22** (relative to the hypotheses of 23.38 (ii), (iii), which are explicit
here: `f` fixes `[κ]`, `[κ+1]`, `[κ*]`, `[(κ+1)*]`, and `f x ∼_R x` (resp. `∼_L`) for all
`x ∈ P_κ` with `κ ≰ x` (resp. `κ* ≰ x`)). Then `f` fixes every admissible cancellable `y`. -/
theorem Pk.fix_cancellable {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f) (hfL : Pk.FixesCapL κ f)
    (hR : Pk.AdmSimR κ f) (hL : Pk.AdmSimL κ f) {y : Pk κ} (hy1 : ¬ phi κ.ord ≤ y.1)
    (hy2 : ¬ psi κ.ord ≤ y.1) (hy : Cancellable y.1) : f y = y := by
  have hx1 : ¬ phi κ.ord ≤ (f.symm y).1 := Pk.adm_map hf.symm hy1
  have hx2 : ¬ psi κ.ord ≤ (f.symm y).1 := Pk.adm_map_L (Pk.FixesCapL.symm hfL) hy2
  have rA := Pk.residue_omega hκ hunc hf hR hx1
  have rB := Pk.residue_omega_mirror hκ hunc hfL hL hx2
  have rC := Pk.residue_omega hκ hunc hf hR hy1
  have rD := Pk.residue_omega_mirror hκ hunc hfL hL hy2
  rw [OrderIso.apply_symm_apply] at rA rB
  refine le_antisymm ?_ (show y.1 ≤ (f y).1 from hy.2 (f y).1 ω ω ω rC.2 rD.2 rC.1)
  have h : y ≤ f.symm y := hy.2 (f.symm y).1 ω ω ω rA.1 rB.1 rA.2
  have := f.monotone h
  rwa [OrderIso.apply_symm_apply] at this

/-! ### Pinned types (Definition and Proposition 25.24) -/

/-- `A ⊆ Y` pins `Y` (25.24), with `μ = |A|`: (P0) `μ ≥ ℵ₀`; (P1) every scattered subset of
`A` has size `< μ`; (P2) for all scattered `S, T`, every `U ⊆ Y` and every embedding
`h : U → S + Y + T`, fewer than `μ` points `a ∈ A ∩ U` have `h a ≠ a`. -/
def PinnedBy (Y : Type u) [LinearOrder Y] (A : Set Y) : Prop :=
  ℵ₀ ≤ #A ∧ (∀ B : Set Y, B ⊆ A → Scattered B → #B < #A) ∧
    ∀ (S T : Type u) [LinearOrder S] [LinearOrder T], Scattered S → Scattered T →
      ∀ (U : Set Y) (h : U ↪o S ⊕ₗ (Y ⊕ₗ T)),
        #{a : U | a.1 ∈ A ∧ h a ≠ toLex (inr (toLex (inl a.1)))} < #A

/-- The values of an embedding into `X + T` outside the preimage of `T` lie in `X`. -/
theorem exists_inl_of_not {X T : Type u} (z : X ⊕ₗ T) (hz : ¬ ∃ t, z = toLex (inr t)) :
    ∃ x, z = toLex (inl x) := by
  rcases lexSum_cases z with h | h
  · exact h
  · exact absurd h hz

theorem exists_inr_of_not {S X : Type u} (z : S ⊕ₗ X) (hz : ¬ ∃ t, z = toLex (inl t)) :
    ∃ x, z = toLex (inr x) := by
  rcases lexSum_cases z with h | h
  · exact absurd h hz
  · exact h

/-- **Proposition 25.24** (ZFC). If `A` pins `Y`, `s₁, t₁, s₂, t₂` are scattered and
`Y ≤ X + T₁`, `Y ≤ S₁ + X`, `X ≤ S₂ + Y + T₂`, then `Y ≤ X`. -/
theorem pinned_cancel {Y X S₁ T₁ S₂ T₂ : Type u} [LinearOrder Y] [LinearOrder X]
    [LinearOrder S₁] [LinearOrder T₁] [LinearOrder S₂] [LinearOrder T₂] {A : Set Y}
    (hA : PinnedBy Y A) (hS₁ : Scattered S₁) (hT₁ : Scattered T₁) (hS₂ : Scattered S₂)
    (hT₂ : Scattered T₂) (h₁ : Emb Y (X ⊕ₗ T₁)) (h₂ : Emb Y (S₁ ⊕ₗ X))
    (h₃ : Emb X (S₂ ⊕ₗ (Y ⊕ₗ T₂))) : Emb Y X := by
  classical
  obtain ⟨hμ, hP1, hP2⟩ := hA
  obtain ⟨a'⟩ := h₁
  obtain ⟨b'⟩ := h₂
  obtain ⟨c⟩ := h₃
  -- the end pieces
  let F : Set Y := {y | ∃ t, a' y = toLex (inr t)}
  let I : Set Y := {y | ∃ s, b' y = toLex (inl s)}
  have hFup : ∀ y y', y ≤ y' → y ∈ F → y' ∈ F := by
    intro y y' hyy' ⟨t, ht⟩
    by_contra hn
    obtain ⟨x, hx⟩ := exists_inl_of_not (a' y') hn
    have := a'.monotone hyy'
    rw [ht, hx] at this
    exact Sum.Lex.not_inr_le_inl this
  have hIlow : ∀ y y', y' ≤ y → y ∈ I → y' ∈ I := by
    intro y y' hyy' ⟨t, ht⟩
    by_contra hn
    obtain ⟨x, hx⟩ := exists_inr_of_not (b' y') hn
    have := b'.monotone hyy'
    rw [ht, hx] at this
    exact Sum.Lex.not_inr_le_inl this
  have hFs : Scattered F := hT₁.of_emb (emb_of_lift (fun y : F => a' y.1)
    (fun _ _ h => a'.strictMono h) (fun t : T₁ => (toLex (inr t) : X ⊕ₗ T₁))
    (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h) (fun y => let ⟨t, ht⟩ := y.2; ⟨t, ht.symm⟩))
  have hIs : Scattered I := hS₁.of_emb (emb_of_lift (fun y : I => b' y.1)
    (fun _ _ h => b'.strictMono h) (fun t : S₁ => (toLex (inl t) : S₁ ⊕ₗ X))
    (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h) (fun y => let ⟨t, ht⟩ := y.2; ⟨t, ht.symm⟩))
  -- the restricted maps into `X`
  have haX : ∀ y : (Fᶜ : Set Y), ∃ x, a' y.1 = toLex (inl x) := fun y =>
    exists_inl_of_not _ y.2
  have hbX : ∀ y : (Iᶜ : Set Y), ∃ x, b' y.1 = toLex (inr x) := fun y =>
    exists_inr_of_not _ y.2
  choose a ha using haX
  choose b hb using hbX
  have ha_mono : StrictMono a := by
    intro y y' h
    have := a'.strictMono (show y.1 < y'.1 from h)
    rw [ha, ha] at this
    exact Sum.Lex.inl_lt_inl_iff.1 this
  have hb_mono : StrictMono b := by
    intro y y' h
    have := b'.strictMono (show y.1 < y'.1 from h)
    rw [hb, hb] at this
    exact Sum.Lex.inr_lt_inr_iff.1 this
  let ca : (Fᶜ : Set Y) ↪o S₂ ⊕ₗ (Y ⊕ₗ T₂) :=
    OrderEmbedding.ofStrictMono (fun y => c (a y)) (fun _ _ h => c.strictMono (ha_mono h))
  let cb : (Iᶜ : Set Y) ↪o S₂ ⊕ₗ (Y ⊕ₗ T₂) :=
    OrderEmbedding.ofStrictMono (fun y => c (b y)) (fun _ _ h => c.strictMono (hb_mono h))
  -- the bad set
  let M₁ := {y : (Fᶜ : Set Y) | y.1 ∈ A ∧ ca y ≠ toLex (inr (toLex (inl y.1)))}
  let M₂ := {y : (Iᶜ : Set Y) | y.1 ∈ A ∧ cb y ≠ toLex (inr (toLex (inl y.1)))}
  have hM₁ := hP2 S₂ T₂ hS₂ hT₂ _ ca
  have hM₂ := hP2 S₂ T₂ hS₂ hT₂ _ cb
  have hB₁ := hP1 (A ∩ F) Set.inter_subset_left
    (hFs.of_emb (emb_of_subset Set.inter_subset_right))
  have hB₂ := hP1 (A ∩ I) Set.inter_subset_left
    (hIs.of_emb (emb_of_subset Set.inter_subset_right))
  let Bad : Set Y := ((A ∩ F) ∪ (A ∩ I)) ∪ ((Subtype.val '' M₁) ∪ (Subtype.val '' M₂))
  have hBad : #Bad < #A := by
    refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hμ ?_ ?_)
    · exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hμ hB₁ hB₂)
    · refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hμ ?_ ?_)
      · exact lt_of_le_of_lt Cardinal.mk_image_le hM₁
      · exact lt_of_le_of_lt Cardinal.mk_image_le hM₂
  obtain ⟨m, hmA, hmBad⟩ : ∃ m ∈ A, m ∉ Bad := by
    by_contra hc
    push Not at hc
    exact absurd (Cardinal.mk_le_mk_of_subset hc) (not_le.2 hBad)
  have hmF : m ∉ F := fun h => hmBad (Or.inl (Or.inl ⟨hmA, h⟩))
  have hmI : m ∉ I := fun h => hmBad (Or.inl (Or.inr ⟨hmA, h⟩))
  have hca : ca ⟨m, hmF⟩ = toLex (inr (toLex (inl m))) := by
    by_contra h
    exact hmBad (Or.inr (Or.inl ⟨⟨m, hmF⟩, ⟨hmA, h⟩, rfl⟩))
  have hcb : cb ⟨m, hmI⟩ = toLex (inr (toLex (inl m))) := by
    by_contra h
    exact hmBad (Or.inr (Or.inr ⟨⟨m, hmI⟩, ⟨hmA, h⟩, rfl⟩))
  have hab : a ⟨m, hmF⟩ = b ⟨m, hmI⟩ := c.injective (hca.trans hcb.symm)
  -- gluing
  have hle : ∀ y, y ≤ m → y ∈ (Fᶜ : Set Y) := fun y hy hyF => hmF (hFup y m hy hyF)
  have hgt : ∀ y, ¬ y ≤ m → y ∈ (Iᶜ : Set Y) := fun y hy hyI =>
    hmI (hIlow y m (le_of_lt (not_le.1 hy)) hyI)
  let G : Y → X := fun y => if h : y ≤ m then a ⟨y, hle y h⟩ else b ⟨y, hgt y h⟩
  refine Emb.ofStrictMono G (fun y y' hyy' => ?_)
  by_cases h' : y' ≤ m
  · have h : y ≤ m := hyy'.le.trans h'
    simp only [G, dite_eq_left h, dite_eq_left h']
    exact ha_mono hyy'
  · by_cases h : y ≤ m
    · simp only [G, dite_eq_left h, dite_eq_right h']
      calc a ⟨y, hle y h⟩ ≤ a ⟨m, hmF⟩ := ha_mono.monotone (show y ≤ m from h)
        _ = b ⟨m, hmI⟩ := hab
        _ < b ⟨y', hgt y' h'⟩ := hb_mono (show m < y' from not_le.1 h')
    · simp only [G, dite_eq_right h, dite_eq_right h']
      exact hb_mono hyy'

/-- A class is *pinned* (25.24) if it is not scattered and some representative is pinned by
some subset. -/
def Pinned (y : LOP.{u}) : Prop :=
  ¬ Scattered y.rep ∧ ∃ (Y : Type u) (_ : LinearOrder Y) (A : Set Y), LOP.mk Y = y ∧ PinnedBy Y A

/-- **Proposition 25.24** (ZFC). Every pinned class is cancellable. -/
theorem Pinned.cancellable {y : LOP.{u}} (hy : Pinned y) : Cancellable y := by
  obtain ⟨hns, Y, _, A, rfl, hA⟩ := hy
  refine ⟨hns, fun x γ γ' δ h₁ h₂ h₃ => ?_⟩
  have e := equi_rep_mk Y
  have h0 : Scattered (PEmpty.{u + 1}) := Laver.scattered_of_finite
  have := pinned_cancel (S₂ := PEmpty.{u + 1}) hA (scattered_ord_dual δ) (scattered_ord γ) h0
    (scattered_ord γ') (e.2.trans (emb_of_le_padd_phi h₁)) (e.2.trans (emb_of_le_padd_psi h₂))
    ((emb_of_le_padd_phi h₃).trans ((e.1.sum_mono_left).trans emb_sum_right))
  exact (LOP.mk_le_iff _).2 this

/-! ### Corollary 25.27 (refined reduction) -/

/-- The residual types of 25.27: non-scattered, with the 23.34 shape and its mirror, outside
`𝔉`, and not pinned. -/
def Residual (x : LOP.{u}) : Prop :=
  ¬ Scattered x.rep ∧ RShapeP x ∧ LShapeP x ∧ ¬ InF x ∧ ¬ Pinned x

/-- Under (S), a class moved by a bracket-rigid `f`, and its image, are residual and not
cancellable (23.34 and mirror, 25.20 (c), 25.24). -/
theorem BR.residual_of_moved {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    {x : LOP.{u}} (hx : f x ≠ x) :
    Residual x ∧ Residual (f x) ∧ ¬ Cancellable x ∧ ¬ Cancellable (f x) := by
  obtain ⟨hnx, -, hRx⟩ := RBR.shape_of_moved hBR.1 hS hx
  obtain ⟨-, -, hLx⟩ := LBR.shape_of_moved hBR.2 hS hx
  have hy : f.symm (f x) ≠ f x := by
    rw [OrderIso.symm_apply_apply]; exact fun h => hx h.symm
  obtain ⟨hny, -, hRy⟩ := RBR.shape_of_moved (RBR.symm hBR.1) hS.symm hy
  obtain ⟨-, -, hLy⟩ := LBR.shape_of_moved (LBR.symm hBR.2) hS.symm hy
  obtain ⟨hFx, hFy⟩ := BR.not_inF_of_moved hBR hS hx
  obtain ⟨hCx, hCy⟩ := BR.not_cancellable_of_moved hBR hx
  exact ⟨⟨hnx, hRx, hLx, hFx, fun h => hCx h.cancellable⟩,
    ⟨hny, hRy, hLy, hFy, fun h => hCy h.cancellable⟩, hCx, hCy⟩

/-- **Corollary 25.27, first hypothesis** (GBC, (S)). If every residual type is cancellable,
every bracket-rigid `f` satisfying (S) is the identity. -/
theorem eq_refl_of_BR_of_residual_cancellable {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f)
    (hS : ScatRigid f) (H : ∀ x : LOP.{u}, Residual x → Cancellable x) :
    f = OrderIso.refl _ := by
  ext x
  change f x = x
  by_contra hx
  obtain ⟨hR, -, hC, -⟩ := BR.residual_of_moved hBR hS hx
  exact hC (H x hR)

/-- **Corollary 25.27, second hypothesis** (GBC, (S)). If (BR_ω) holds for all pairs of
residual types, every bracket-rigid `f` satisfying (S) is the identity. -/
theorem eq_refl_of_BR_of_residual_BRomega {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f)
    (hS : ScatRigid f)
    (H : ∀ x y : LOP.{u}, Residual x → Residual y →
      y ≤ padd x (phi ω) → x ≤ padd y (phi ω) → y ≤ padd (psi ω) x →
      x ≤ padd (psi ω) y → x = y) :
    f = OrderIso.refl _ := by
  ext x
  change f x = x
  by_contra hx
  obtain ⟨hRx, hRy, -, -⟩ := BR.residual_of_moved hBR hS hx
  obtain ⟨a1, a2⟩ := hBR.1.residue_omega x
  obtain ⟨b1, b2⟩ := hBR.2.residue_omega x
  exact hx (H x (f x) hRx hRy a1 a2 b1 b2).symm

/-- **Corollary 25.27** (the equivalence, for automorphisms satisfying (S)): under either
hypothesis, a bracket-rigid `f` satisfying (S) is the identity, i.e. for such `f`,
`BR f ↔ f = id`. -/
theorem BR_iff_eq_refl_of_residual {f : LOP.{u} ≃o LOP.{u}} (hS : ScatRigid f)
    (H : (∀ x : LOP.{u}, Residual x → Cancellable x) ∨
      ∀ x y : LOP.{u}, Residual x → Residual y →
        y ≤ padd x (phi ω) → x ≤ padd y (phi ω) → y ≤ padd (psi ω) x →
        x ≤ padd (psi ω) y → x = y) :
    BR f ↔ f = OrderIso.refl _ := by
  constructor
  · intro hBR
    rcases H with H | H
    · exact eq_refl_of_BR_of_residual_cancellable hBR hS H
    · exact eq_refl_of_BR_of_residual_BRomega hBR hS H
  · rintro rfl
    exact ⟨fun x => simR_refl x, fun x => simL_refl x⟩

end LOEmb.Round19
