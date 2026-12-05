import LOEmb.Round17.ConeOrder

/-!
# Round 17: open types, bracket rigidity and fixed ordinal tails (report 23.28, 23.32, 23.33, 23.35)

Stated for `LOP` (the antisymmetrization of embeddability on linear orders in `Type u`, Round 14)
and order automorphisms `f : LOP ≃o LOP`. Sums of classes are `padd p q = [p.rep + q.rep]`;
ordinals enter through `phi` (Round 15).
-/

universe u

namespace LOEmb.Round17

open LOEmb LOEmb.Round14 LOEmb.Round15 Sum Ordinal

/-! ### Sums of classes -/

/-- Ordered sum of classes. -/
noncomputable def padd (p q : LOP.{u}) : LOP.{u} := LOP.mk (p.rep ⊕ₗ q.rep)

theorem equi_rep_mk (L : Type u) [LinearOrder L] : Equi (LOP.mk L).rep L :=
  ⟨(LOP.le_mk_iff _).1 le_rfl, (LOP.mk_le_iff _).1 le_rfl⟩

theorem padd_mk (L M : Type u) [LinearOrder L] [LinearOrder M] :
    padd (LOP.mk L) (LOP.mk M) = LOP.mk (L ⊕ₗ M) := by
  have h := (equi_rep_mk L).sum (equi_rep_mk M)
  exact LOP.mk_eq_mk h.1 h.2

theorem padd_mono {p p' q q' : LOP.{u}} (hp : p ≤ p') (hq : q ≤ q') : padd p q ≤ padd p' q' :=
  LOP.mk_le_mk.2 (((LOP.le_iff _ _).1 hp).sum ((LOP.le_iff _ _).1 hq))

theorem le_padd_left (p q : LOP.{u}) : p ≤ padd p q := by
  conv_lhs => rw [← LOP.mk_rep p]
  exact LOP.mk_le_mk.2 emb_sum_left

theorem le_padd_right (p q : LOP.{u}) : q ≤ padd p q := by
  conv_lhs => rw [← LOP.mk_rep q]
  exact LOP.mk_le_mk.2 emb_sum_right

theorem padd_phi (q : LOP.{u}) (γ : Ordinal.{u}) :
    padd q (phi γ) = LOP.mk (q.rep ⊕ₗ γ.ToType) := by
  conv_lhs => rw [← LOP.mk_rep q]
  exact padd_mk _ _

/-! ### Brackets and R-open classes -/

/-- `x ∼_R y`: `x ≤ y + γ` and `y ≤ x + γ'` for some ordinals `γ, γ'`. -/
def SimR (x y : LOP.{u}) : Prop :=
  (∃ γ : Ordinal.{u}, x ≤ padd y (phi γ)) ∧ ∃ γ : Ordinal.{u}, y ≤ padd x (phi γ)

theorem SimR.symm {x y : LOP.{u}} (h : SimR x y) : SimR y x := ⟨h.2, h.1⟩

/-- `f` is R-bracket-rigid. -/
def RBR (f : LOP.{u} ≃o LOP.{u}) : Prop := ∀ x, SimR (f x) x

theorem RBR.symm {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) : RBR f.symm := by
  intro x
  have := hf (f.symm x)
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

theorem RBR.symm_iff {f : LOP.{u} ≃o LOP.{u}} : RBR f.symm ↔ RBR f :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- A class is R-open if some representative is R-open (`T(X) = ∅`). -/
def ROpenP (p : LOP.{u}) : Prop :=
  ∃ (L : Type u) (_ : LinearOrder L), ROpen L ∧ LOP.mk L = p

theorem ROpenP.le_of_le_padd_phi {p q : LOP.{u}} {γ : Ordinal.{u}} (hp : ROpenP p)
    (h : p ≤ padd q (phi γ)) : p ≤ q := by
  obtain ⟨L, _, hL, rfl⟩ := hp
  rw [padd_phi, LOP.mk_le_mk] at h
  exact (LOP.mk_le_iff _).2 (hL.emb_left h)

/-- **Theorem 23.28.** An R-bracket-rigid automorphism fixes every R-open class. -/
theorem RBR.fix_ROpen {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) {x : LOP.{u}} (hx : ROpenP x) :
    f x = x := by
  have h1 : x ≤ f x := by
    obtain ⟨γ, hγ⟩ := (hf x).2
    exact hx.le_of_le_padd_phi hγ
  have h2 : x ≤ f.symm x := by
    obtain ⟨γ, hγ⟩ := (hf.symm x).2
    exact hx.le_of_le_padd_phi hγ
  refine le_antisymm ?_ h1
  have := f.monotone h2
  rwa [OrderIso.apply_symm_apply] at this

/-! ### Theorem 23.32: residues are at most `ω` -/

/-- The class of `ω*·ω`. -/
noncomputable def osoP : LOP.{u} := LOP.mk (ULift.{u} OSO)

theorem ROpenP_padd_oso (x : LOP.{u}) : ROpenP (padd x osoP) :=
  ⟨_, inferInstance, ROpen.sum_oso x.rep, by
    conv_rhs => rw [← LOP.mk_rep x]
    exact (padd_mk _ _).symm⟩

theorem emb_nat_of_wf_emb_oso {F : Type u} [LinearOrder F] [WellFoundedLT F] (h : Emb F OSO) :
    Emb F ℕ := by
  obtain ⟨g⟩ := h
  have : WellFoundedLT (Set.range g) :=
    wellFoundedLT_of_emb (Emb.ofIso g.orderIso.symm)
  exact (Emb.ofIso g.orderIso).trans (emb_nat_of_wf_sub_oso _)

theorem padd_phi_omega (x : LOP.{u}) : padd x (phi ω) = LOP.mk (x.rep ⊕ₗ ULift.{u} ℕ) := by
  rw [phi_omega]
  conv_lhs => rw [← LOP.mk_rep x]
  exact padd_mk _ _

theorem RBR.le_padd_omega {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) (x : LOP.{u}) :
    f x ≤ padd x (phi ω) := by
  have hO : f (padd x osoP) = padd x osoP := hf.fix_ROpen (ROpenP_padd_oso x)
  have h1 : f x ≤ padd x osoP := by
    rw [← hO]; exact f.monotone (le_padd_left _ _)
  obtain ⟨γ, h2⟩ := (hf x).1
  have e1 : Emb (f x).rep (x.rep ⊕ₗ ULift.{u} OSO) := by
    have : padd x osoP = LOP.mk (x.rep ⊕ₗ ULift.{u} OSO) := by
      conv_lhs => rw [← LOP.mk_rep x]
      exact padd_mk _ _
    rw [this] at h1
    exact (LOP.le_mk_iff _).1 h1
  have e2 : Emb (f x).rep (x.rep ⊕ₗ γ.ToType) := by
    rw [padd_phi] at h2
    exact (LOP.le_mk_iff _).1 h2
  obtain ⟨F, -, hF, hFO, hFγ⟩ := removal e1 e2
  have : WellFoundedLT F := wellFoundedLT_of_emb hFγ
  have hFN : Emb F (ULift.{u} ℕ) :=
    (emb_nat_of_wf_emb_oso (hFO.trans (Emb.ofStrictMono ULift.down fun _ _ h => h))).trans
      (Emb.ofStrictMono ULift.up fun _ _ h => h)
  rw [padd_phi_omega, ← LOP.mk_rep (f x), LOP.mk_le_mk]
  exact hF.trans (Emb.refl _ |>.sum hFN)

/-- **Theorem 23.32.** `f(x) ≤ x + ω` and `x ≤ f(x) + ω`. -/
theorem RBR.residue_omega {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) (x : LOP.{u}) :
    f x ≤ padd x (phi ω) ∧ x ≤ padd (f x) (phi ω) := by
  refine ⟨hf.le_padd_omega x, ?_⟩
  have := hf.symm.le_padd_omega (f x)
  rwa [OrderIso.symm_apply_apply] at this

/-- **23.32, first consequence.** `f` fixes every `x` with `x + ω ≤ x`. -/
theorem RBR.fix_of_absorbs_omega {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) {x : LOP.{u}}
    (hx : padd x (phi ω) ≤ x) : f x = x := by
  refine le_antisymm ((hf.residue_omega x).1.trans hx) ?_
  have h := (hf.symm.residue_omega x).1.trans hx
  have := f.monotone h
  rwa [OrderIso.apply_symm_apply] at this

/-- The least class (the empty order) is fixed by every automorphism. -/
theorem fix_of_isEmpty (f : LOP.{u} ≃o LOP.{u}) {x : LOP.{u}} (hx : IsEmpty x.rep) : f x = x := by
  have hbot : ∀ y : LOP.{u}, x ≤ y := fun y => (LOP.le_iff _ _).2 Emb.of_isEmpty
  refine le_antisymm ?_ (hbot _)
  have := f.monotone (hbot (f.symm x))
  rwa [OrderIso.apply_symm_apply] at this

/-- **23.32, idempotent case.** `f` fixes every additively idempotent class (`x + x ≤ x`). -/
theorem RBR.fix_of_idem {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) {x : LOP.{u}}
    (hx : padd x x ≤ x) : f x = x := by
  rcases isEmpty_or_nonempty x.rep with he | ⟨⟨a⟩⟩
  · exact fix_of_isEmpty f he
  apply hf.fix_of_absorbs_omega
  by_cases hwf : WellFoundedGT x.rep
  · exfalso
    exact not_emb_sum_self_of_wfGT a ((LOP.mk_le_iff _).1 hx)
  · have hω : phi ω ≤ x := by
      rw [phi_omega, LOP.mk_le_iff]; exact emb_ulift_nat_of_not_wfGT _ hwf
    exact (padd_mono le_rfl hω).trans hx

/-! ### Theorem 23.33: ordinal tails of R-open classes -/

theorem RBR.maps_tail {g : LOP.{u} ≃o LOP.{u}} (hg : RBR g) {v : LOP.{u}} (hv : ROpenP v)
    (β : Ordinal.{u}) : ∃ β' : Ordinal.{u}, g (padd v (phi β)) = padd v (phi β') := by
  have hfix : g v = v := hg.fix_ROpen hv
  obtain ⟨V, _, hV, rfl⟩ := hv
  set x := padd (LOP.mk V) (phi β) with hx
  have hxmk : x = LOP.mk (V ⊕ₗ β.ToType) := padd_mk _ _
  obtain ⟨γ, hγ⟩ := (hg x).1
  rw [padd_phi, LOP.le_mk_iff] at hγ
  have hγ' : Emb (g x).rep (V ⊕ₗ (β.ToType ⊕ₗ γ.ToType)) := by
    refine hγ.trans ((Emb.sum_mono_left ?_).trans equi_sum_assoc.1)
    rw [hxmk]; exact (equi_rep_mk _).1
  obtain ⟨e⟩ := hγ'
  set F := trace e
  have hFwf : WellFoundedLT F := wellFoundedLT_of_emb (emb_trace e)
  have hc : Emb (Fᶜ : Set (g x).rep) V := emb_compl_trace e
  have hVy : Emb V (g x).rep := by
    rw [← LOP.mk_le_iff, ← hfix]
    exact g.monotone (le_padd_left _ _)
  have hsplit := equi_split_upper F (isUpperSet_trace e)
  have hVc : Emb V (Fᶜ : Set (g x).rep) := hV.emb_left (hVy.trans hsplit.1)
  refine ⟨typeLT F, ?_⟩
  rw [← mk_eq_phi, padd_mk]
  calc g x = LOP.mk (g x).rep := (LOP.mk_rep _).symm
    _ = _ := LOP.mk_eq_mk (hsplit.1.trans (hc.sum_mono_left)) ((hVc.sum_mono_left).trans hsplit.2)

/-- **Theorem 23.33.** An R-bracket-rigid `f` fixes `v + β` for every R-open `v` and every
ordinal `β`. (No normalization; `v` may be empty.) -/
theorem RBR.fix_tail {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) {v : LOP.{u}} (hv : ROpenP v)
    (β : Ordinal.{u}) : f (padd v (phi β)) = padd v (phi β) := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  set s : Ordinal.{u} → LOP.{u} := fun b => padd v (phi b) with hs
  have hsmono : ∀ {a b}, a ≤ b → s a ≤ s b := fun h => padd_mono le_rfl (phi_le_phi.2 h)
  change f (s β) = s β
  obtain ⟨β', h'⟩ := hf.maps_tail hv β
  obtain ⟨β'', h''⟩ := hf.symm.maps_tail hv β
  change f (s β) = s β' at h'
  change f.symm (s β) = s β'' at h''
  rcases lt_or_ge β' β with hlt | hge
  · have h1 : f (s β') = s β' := ih β' hlt
    have h2 : s β' = s β := f.injective (h1.trans h'.symm)
    rw [h', h2]
  rcases lt_or_ge β'' β with hlt' | hge'
  · have h1 : f (s β'') = s β'' := ih β'' hlt'
    rw [← h'', OrderIso.apply_symm_apply] at h1
    have h2 := congrArg f h1
    rw [OrderIso.apply_symm_apply] at h2
    exact h2
  · apply le_antisymm
    · have := f.monotone (h''.symm ▸ hsmono hge' : s β ≤ f.symm (s β))
      rwa [OrderIso.apply_symm_apply] at this
    · rw [h']; exact hsmono hge

/-! ### Corollary 23.35 -/

/-- **Corollary 23.35.** If `f` is R-bracket-rigid, `x` is not scattered and `f x = r + x`,
then `f x = x`. -/
theorem RBR.fix_of_eq_padd_left {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) {x r : LOP.{u}}
    (hx : ¬ Scattered x.rep) (hr : f x = padd r x) : f x = x := by
  obtain ⟨γ, hγ⟩ := (hf x).1
  rw [hr, padd_phi] at hγ
  have h1 : Emb (r.rep ⊕ₗ x.rep) (x.rep ⊕ₗ γ.ToType) := LOP.mk_le_mk.1 hγ
  have h2 : padd r x ≤ x := (LOP.mk_le_iff _).2 (shift hx h1)
  rw [hr]
  exact le_antisymm h2 (le_padd_right _ _)


/-! ### Theorem 23.29: the implications (a) ⇒ (b) ⇒ (c) ⇒ (d) -/

/-- The class of `ℚ`. -/
noncomputable def ratP : LOP.{u} := LOP.mk (ULift.{u} ℚ)

theorem ROpenP_padd_rat (x : LOP.{u}) : ROpenP (padd x ratP) :=
  ⟨_, inferInstance, ROpen.sum_rat x.rep, by
    conv_rhs => rw [← LOP.mk_rep x]
    exact (padd_mk _ _).symm⟩

/-- **23.29 (a) ⇒ (b) ⇒ (c) ⇒ (d)** (the easy half; no normalization). For an R-bracket-rigid
`f`: (b) every R-open class is fixed; (c) every `x + ℚ` is fixed; (d) for every `c`, every
`w + ℚ` with `w ≥ c` is fixed. -/
theorem RBR.cone_chain {f : LOP.{u} ≃o LOP.{u}} (hf : RBR f) :
    (∀ x, ROpenP x → f x = x) ∧ (∀ x, f (padd x ratP) = padd x ratP) ∧
      ∀ c w : LOP.{u}, c ≤ w → f (padd w ratP) = padd w ratP :=
  ⟨fun _ hx => hf.fix_ROpen hx, fun x => hf.fix_ROpen (ROpenP_padd_rat x),
    fun _ w _ => hf.fix_ROpen (ROpenP_padd_rat w)⟩

/-! ### Mirror forms, by conjugation with the reversal `r` -/

theorem rev_padd (p q : LOP.{u}) : LOP.rev (padd p q) = padd (LOP.rev q) (LOP.rev p) := by
  rw [LOP.rev_apply, padd, LOP.revf_mk]
  change _ = padd (LOP.mk (q.rep)ᵒᵈ) (LOP.mk (p.rep)ᵒᵈ)
  rw [padd_mk]
  exact LOP.mk_eq_mk equi_sum_dual.1 equi_sum_dual.2

/-- `x ∼_L y`: `x ≤ δ* + y` and `y ≤ δ'* + x` for some ordinals `δ, δ'`. -/
def SimL (x y : LOP.{u}) : Prop :=
  (∃ δ : Ordinal.{u}, x ≤ padd (psi δ) y) ∧ ∃ δ : Ordinal.{u}, y ≤ padd (psi δ) x

/-- `f` is L-bracket-rigid. -/
def LBR (f : LOP.{u} ≃o LOP.{u}) : Prop := ∀ x, SimL (f x) x

/-- A class is L-open if its reversal is R-open. -/
def LOpenP (p : LOP.{u}) : Prop := ROpenP (LOP.rev p)

theorem rev_le_rev_iff {p q : LOP.{u}} : LOP.rev p ≤ LOP.rev q ↔ p ≤ q := LOP.rev.le_iff_le

theorem simL_iff (x y : LOP.{u}) : SimL x y ↔ SimR (LOP.rev x) (LOP.rev y) := by
  have key : ∀ (a b : LOP.{u}) (δ : Ordinal.{u}),
      a ≤ padd (psi δ) b ↔ LOP.rev a ≤ padd (LOP.rev b) (phi δ) := by
    intro a b δ
    rw [← rev_le_rev_iff, rev_padd, rev_psi]
  simp only [SimL, SimR, key]

/-- Conjugation by reversal: `x ↦ r(f(r x))`. -/
noncomputable def conjRev (f : LOP.{u} ≃o LOP.{u}) : LOP.{u} ≃o LOP.{u} :=
  (LOP.rev.trans f).trans LOP.rev

theorem conjRev_apply (f : LOP.{u} ≃o LOP.{u}) (x : LOP.{u}) :
    conjRev f x = LOP.rev (f (LOP.rev x)) := rfl

theorem conjRev_symm (f : LOP.{u} ≃o LOP.{u}) : (conjRev f).symm = conjRev f.symm := by
  ext x
  rw [OrderIso.symm_apply_eq, conjRev_apply, conjRev_apply, rev_rev, OrderIso.apply_symm_apply,
    rev_rev]

theorem lbr_iff_rbr_conj (f : LOP.{u} ≃o LOP.{u}) : LBR f ↔ RBR (conjRev f) := by
  constructor
  · intro h x
    have := (simL_iff _ _).1 (h (LOP.rev x))
    rwa [rev_rev] at this
  · intro h x
    rw [simL_iff]
    have := h (LOP.rev x)
    rwa [conjRev_apply, rev_rev] at this

theorem fix_of_conj_fix (f : LOP.{u} ≃o LOP.{u}) {x : LOP.{u}}
    (h : conjRev f (LOP.rev x) = LOP.rev x) : f x = x := by
  rw [conjRev_apply, rev_rev] at h
  exact LOP.rev.injective h

/-- **Theorem 23.28, mirror.** An L-bracket-rigid automorphism fixes every L-open class. -/
theorem LBR.fix_LOpen {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) {x : LOP.{u}} (hx : LOpenP x) :
    f x = x :=
  fix_of_conj_fix f (((lbr_iff_rbr_conj f).1 hf).fix_ROpen hx)

/-- **Theorem 23.32, mirror.** `f(x) ≤ ω* + x` and `x ≤ ω* + f(x)`. -/
theorem LBR.residue_omega {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) (x : LOP.{u}) :
    f x ≤ padd (psi ω) x ∧ x ≤ padd (psi ω) (f x) := by
  have h := ((lbr_iff_rbr_conj f).1 hf).residue_omega (LOP.rev x)
  rw [conjRev_apply, rev_rev] at h
  constructor
  · rw [← rev_le_rev_iff, rev_padd, rev_psi]; exact h.1
  · rw [← rev_le_rev_iff, rev_padd, rev_psi]; exact h.2

/-- **23.32, mirror consequence.** `f` fixes every `x` with `ω* + x ≤ x`. -/
theorem LBR.fix_of_absorbs_omega {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) {x : LOP.{u}}
    (hx : padd (psi ω) x ≤ x) : f x = x := by
  apply fix_of_conj_fix
  apply ((lbr_iff_rbr_conj f).1 hf).fix_of_absorbs_omega
  rw [← rev_psi, ← rev_padd, rev_le_rev_iff]; exact hx

/-- **Theorem 23.33, mirror.** An L-bracket-rigid `f` fixes `β* + w` for L-open `w`. -/
theorem LBR.fix_tail {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) {w : LOP.{u}} (hw : LOpenP w)
    (β : Ordinal.{u}) : f (padd (psi β) w) = padd (psi β) w := by
  apply fix_of_conj_fix
  rw [rev_padd, rev_psi]
  exact ((lbr_iff_rbr_conj f).1 hf).fix_tail hw β

/-- **Corollary 23.35, mirror.** If `f` is L-bracket-rigid, `x` is not scattered and
`f x = x + r`, then `f x = x`. -/
theorem LBR.fix_of_eq_padd_right {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) {x r : LOP.{u}}
    (hx : ¬ Scattered x.rep) (hr : f x = padd x r) : f x = x := by
  have hx' : ¬ Scattered (LOP.rev x).rep := by
    intro hs
    apply hx
    have h1 : Emb (LOP.rev x).rep (x.rep)ᵒᵈ := (LOP.le_mk_iff _).1 le_rfl
    have h2 : Emb (x.rep)ᵒᵈ (LOP.rev x).rep := (LOP.mk_le_iff _).1 le_rfl
    exact scattered_dual_iff.1 ((Equi.scattered_iff ⟨h2, h1⟩).2 hs)
  apply fix_of_conj_fix
  apply ((lbr_iff_rbr_conj f).1 hf).fix_of_eq_padd_left hx' (r := LOP.rev r)
  rw [conjRev_apply, rev_rev, hr, rev_padd]

/-! ### Two-sided summary -/

/-- `f` is bracket-rigid (both sides). -/
def BR (f : LOP.{u} ≃o LOP.{u}) : Prop := RBR f ∧ LBR f

/-- Summary for a bracket-rigid `f` (the unconditional parts of 23.36, no normalization):
R-open and L-open classes, classes absorbing `ω` on either side, additively idempotent classes,
and ordinal tails `v + β`, `β* + w` of R-open `v` / L-open `w` are fixed. -/
theorem BR.fixes {f : LOP.{u} ≃o LOP.{u}} (hf : BR f) :
    (∀ x, ROpenP x → f x = x) ∧ (∀ x, LOpenP x → f x = x) ∧
    (∀ x, padd x (phi ω) ≤ x → f x = x) ∧ (∀ x, padd (psi ω) x ≤ x → f x = x) ∧
    (∀ x, padd x x ≤ x → f x = x) ∧
    (∀ v, ROpenP v → ∀ β, f (padd v (phi β)) = padd v (phi β)) ∧
    (∀ w, LOpenP w → ∀ β, f (padd (psi β) w) = padd (psi β) w) :=
  ⟨fun _ h => hf.1.fix_ROpen h, fun _ h => hf.2.fix_LOpen h,
   fun _ h => hf.1.fix_of_absorbs_omega h, fun _ h => hf.2.fix_of_absorbs_omega h,
   fun _ h => hf.1.fix_of_idem h, fun _ h β => hf.1.fix_tail h β, fun _ h β => hf.2.fix_tail h β⟩

end LOEmb.Round17
