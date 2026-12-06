import LOEmb.Round18.Bracket

/-!
# Round 19: WCI types and their invariance (report, Proposition 25.26)

`z` is WCI if `z ≤ a + b` implies `z ≤ a + γ` or `z ≤ δ* + b` for some ordinals `γ, δ`.

* `WCI_of_ci` (CI ⊆ WCI), `WCI_of_wellFounded` (every ordinal is WCI), `WCI_rev`.
* `WCI_map` (**25.26**): every automorphism of `P` maps WCI onto WCI, **relative to the explicit
  hypothesis `SpacerJoinHom`** (Theorem 22.44 (b) of the report for normalized automorphisms:
  `f(c ⊞ y) = f(c) ⊞ f(y)` for `(κ, κ)`-admissible `c, y`, `κ` regular, where
  `c ⊞ y = (c + κ) + (κ* + y)`); 22.44 is two-referee in the report and not formalized.
-/

set_option linter.style.numericProjections false

universe u

namespace LOEmb.Round19

open LOEmb LOEmb.Round14 LOEmb.Round15 LOEmb.Round17 LOEmb.Round18 Sum Ordinal
  Cardinal

/-- `z` is WCI. -/
def WCI (z : LOP.{u}) : Prop :=
  ∀ a b : LOP.{u}, z ≤ padd a b →
    (∃ γ : Ordinal.{u}, z ≤ padd a (phi γ)) ∨ ∃ δ : Ordinal.{u}, z ≤ padd (psi δ) b

/-! ### Elementary facts -/

theorem padd_assoc (a b c : LOP.{u}) : padd (padd a b) c = padd a (padd b c) := by
  have e1 : Equi (padd a b).rep (a.rep ⊕ₗ b.rep) := equi_rep_mk _
  have e2 : Equi (padd b c).rep (b.rep ⊕ₗ c.rep) := equi_rep_mk _
  have h : Equi ((padd a b).rep ⊕ₗ c.rep) (a.rep ⊕ₗ (padd b c).rep) :=
    (e1.sum (Equi.refl _)).trans (equi_sum_assoc.trans ((Equi.refl _).sum e2.symm))
  exact LOP.mk_eq_mk h.1 h.2

/-- A sum of two ordinal classes is an ordinal class. -/
theorem exists_padd_phi (a b : Ordinal.{u}) : ∃ o, padd (phi a) (phi b) = phi o := by
  refine ⟨typeLT (a.ToType ⊕ₗ b.ToType), ?_⟩
  rw [phi, phi, padd_mk, mk_eq_phi]

theorem exists_padd_psi (a b : Ordinal.{u}) : ∃ o, padd (psi a) (psi b) = psi o := by
  obtain ⟨o, ho⟩ := exists_padd_phi b a
  refine ⟨o, ?_⟩
  apply LOP.rev.injective
  rw [rev_padd, rev_psi, rev_psi, rev_psi, ho]

/-- If `x` is well-ordered and `x ≤ a + b`, then `x ≤ a + γ` for some ordinal `γ`. -/
theorem le_padd_phi_of_wf {x a b : LOP.{u}} [WellFoundedLT x.rep] (h : x ≤ padd a b) :
    ∃ γ : Ordinal.{u}, x ≤ padd a (phi γ) := by
  rw [padd, LOP.le_mk_iff] at h
  obtain ⟨e⟩ := h
  have : WellFoundedLT (trace e) := Round15.wellFoundedLT_of_emb
    (Emb.ofStrictMono (fun z => (z : x.rep)) (fun _ _ h => h))
  obtain ⟨i⟩ := nonempty_iso_toType (trace e)
  refine ⟨typeLT (trace e), ?_⟩
  rw [padd_phi, LOP.le_mk_iff]
  exact (equi_split_upper (trace e) (isUpperSet_trace e)).1.trans
    ((emb_compl_trace e).sum (Emb.ofIso i))

/-- CI ⊆ WCI. The hypothesis is the form `cutIndec_iff_forall_emb_sum` (Round 16) of
`CutIndec z.rep`. -/
theorem WCI_of_ci {z : LOP.{u}}
    (h : ∀ (B C : Type u) [LinearOrder B] [LinearOrder C], Emb z.rep (B ⊕ₗ C) →
      Emb z.rep B ∨ Emb z.rep C) : WCI z := by
  intro a b hz
  rw [padd, LOP.le_mk_iff] at hz
  rcases h _ _ hz with h' | h'
  · exact Or.inl ⟨0, ((LOP.le_iff _ _).2 h').trans (le_padd_left _ _)⟩
  · exact Or.inr ⟨0, ((LOP.le_iff _ _).2 h').trans (le_padd_right _ _)⟩

/-- Every well-ordered class (every ordinal) is WCI. -/
theorem WCI_of_wellFounded {z : LOP.{u}} [WellFoundedLT z.rep] : WCI z := fun _ _ h =>
  Or.inl (le_padd_phi_of_wf h)

theorem WCI_phi (o : Ordinal.{u}) : WCI (phi o) := by
  have : WellFoundedLT (phi o).rep :=
    Round15.wellFoundedLT_of_emb ((LOP.le_mk_iff (L := o.ToType) (phi o)).1 le_rfl)
  exact WCI_of_wellFounded

/-- WCI is invariant under reversal. -/
theorem WCI_rev {z : LOP.{u}} (h : WCI z) : WCI (LOP.rev z) := by
  intro a b hz
  have hz' : z ≤ padd (LOP.rev b) (LOP.rev a) := by
    rw [← rev_le_rev_iff, rev_padd, rev_rev, rev_rev]; exact hz
  rcases h _ _ hz' with ⟨γ, hγ⟩ | ⟨δ, hδ⟩
  · refine Or.inr ⟨γ, ?_⟩
    rw [← rev_le_rev_iff, rev_padd, rev_rev, rev_psi]; exact hγ
  · refine Or.inl ⟨δ, ?_⟩
    rw [← rev_le_rev_iff, rev_padd, rev_rev, rev_phi]; exact hδ

theorem WCI_rev_iff {z : LOP.{u}} : WCI (LOP.rev z) ↔ WCI z :=
  ⟨fun h => by simpa [rev_rev] using WCI_rev h, WCI_rev⟩

/-! ### The spacer join and the invariance -/

/-- The spacer join `c ⊞ y = (c + κ) + (κ* + y)` (single spacer `κ + κ*`). -/
noncomputable def sjoin (κ : Cardinal.{u}) (c y : LOP.{u}) : LOP.{u} :=
  padd (padd c (phi κ.ord)) (padd (psi κ.ord) y)

/-- **Hypothesis (Theorem 22.44 (b) of the report, for normalized automorphisms, single
spacer `λ = κ`).** Not formalized; two-referee in the report. -/
def SpacerJoinHom : Prop :=
  ∀ f : LOP.{u} ≃o LOP.{u}, FixesOrdinals f → ∀ κ : Cardinal.{u}, κ.IsRegular →
    ∀ c y : LOP.{u}, ¬ phi κ.ord ≤ c → ¬ psi κ.ord ≤ c → ¬ phi κ.ord ≤ y → ¬ psi κ.ord ≤ y →
      f (sjoin κ c y) = sjoin κ (f c) (f y)

/-- Mirror of `le_padd_cap_of_le_padd`. -/
theorem le_padd_cap_of_le_padd_mirror {κ : Cardinal.{u}} {x y : LOP.{u}} {γ : Ordinal.{u}}
    (hx : ¬ psi κ.ord ≤ x) (h : x ≤ padd (psi γ) y) : x ≤ padd (psi κ.ord) y := by
  have h' : LOP.rev x ≤ padd (LOP.rev y) (phi γ) := by
    rw [← rev_psi, ← rev_padd, rev_le_rev_iff]; exact h
  have := le_padd_cap_of_le_padd (not_phi_le_rev_iff.2 hx) h'
  rwa [← rev_psi, ← rev_padd, rev_le_rev_iff] at this

/-- A regular cardinal above `|z|`, `|B|`, `|C|`. -/
theorem exists_regular_gt3 (z B C : LOP.{u}) : ∃ κ : Cardinal.{u}, κ.IsRegular ∧
    #z.rep < κ ∧ #B.rep < κ ∧ #C.rep < κ := by
  refine ⟨Order.succ (ℵ₀ + (#z.rep + #B.rep + #C.rep)),
    Cardinal.isRegular_succ (le_add_right le_rfl), ?_, ?_, ?_⟩ <;>
  refine Order.lt_succ_of_le (le_trans ?_ le_add_self)
  · exact le_trans le_self_add le_self_add
  · exact le_trans le_add_self le_self_add
  · exact le_add_self

/-- **Proposition 25.26, core** (relative to `SpacerJoinHom`). A normalized `f` maps WCI
classes to WCI classes. -/
theorem WCI_map_of_normalized (hJ : SpacerJoinHom.{u}) {f : LOP.{u} ≃o LOP.{u}}
    (hf : FixesOrdinals f) {z : LOP.{u}} (hz : WCI z) : WCI (f z) := by
  intro B C hBC
  obtain ⟨κ, hκ, hzκ, hBκ, hCκ⟩ := exists_regular_gt3 z B C
  have hB1 := not_phi_le_of_card_lt hBκ
  have hB2 := not_psi_le_of_card_lt hBκ
  have hC1 := not_phi_le_of_card_lt hCκ
  have hC2 := not_psi_le_of_card_lt hCκ
  have hz1 := not_phi_le_of_card_lt hzκ
  have hz2 := not_psi_le_of_card_lt hzκ
  -- `f z ≤ B ⊞ C`, hence `z ≤ f⁻¹B ⊞ f⁻¹C`
  have h1 : f z ≤ sjoin κ B C :=
    hBC.trans (padd_mono (le_padd_left _ _) (le_padd_right _ _))
  have h2 : z ≤ sjoin κ (f.symm B) (f.symm C) := by
    rw [← hJ f.symm hf.symm κ hκ B C hB1 hB2 hC1 hC2]
    have := f.symm.monotone h1
    rwa [OrderIso.symm_apply_apply] at this
  have hy1 := not_phi_le_map hf.symm hB1
  have hy2 := not_psi_le_map hf.symm hC2
  rcases hz _ _ h2 with ⟨γ, hγ⟩ | ⟨δ, hδ⟩
  · -- `z ≤ (f⁻¹B + κ) + γ = f⁻¹B + o`, hence `z ≤ f⁻¹B + κ`
    obtain ⟨o, ho⟩ := exists_padd_phi κ.ord γ
    rw [padd_assoc, ho] at hγ
    have h3 := le_padd_cap_of_le_padd hz1 hγ
    have h4 := f.monotone h3
    rw [cap_eq hf hκ _ hy1, OrderIso.apply_symm_apply] at h4
    exact Or.inl ⟨κ.ord, h4⟩
  · obtain ⟨o, ho⟩ := exists_padd_psi δ κ.ord
    rw [← padd_assoc, ho] at hδ
    have h3 := le_padd_cap_of_le_padd_mirror hz2 hδ
    have h4 := f.monotone h3
    rw [cap_eq_mirror hf hκ _ hy2, OrderIso.apply_symm_apply] at h4
    exact Or.inr ⟨κ.ord, h4⟩

/-- **Proposition 25.26** (GBC, `Pnorm`; relative to `SpacerJoinHom`). Every automorphism of
`P` maps WCI onto WCI. -/
theorem WCI_map (hJ : SpacerJoinHom.{u}) (f : LOP.{u} ≃o LOP.{u}) (z : LOP.{u}) :
    WCI (f z) ↔ WCI z := by
  have key : ∀ g : LOP.{u} ≃o LOP.{u}, ∀ w, WCI w → WCI (g w) := by
    intro g w hw
    rcases fixesOrdinals_or_rev g with h | h
    · exact WCI_map_of_normalized hJ h hw
    · have := WCI_map_of_normalized hJ h hw
      rw [OrderIso.trans_apply] at this
      exact WCI_rev_iff.1 this
  refine ⟨fun h => ?_, key f z⟩
  have := key f.symm _ h
  rwa [OrderIso.symm_apply_apply] at this

end LOEmb.Round19
