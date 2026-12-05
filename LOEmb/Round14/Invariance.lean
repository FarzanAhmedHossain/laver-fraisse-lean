import LOEmb.Round14.SigmaCondense

/-!
# σ-scatteredness invariance (report, Theorem 20.5(i))

`LOT.{u}` is the type of (bundled) linear orders with carrier in `Type u`, preordered by
embeddability; `LOP.{u} := Antisymmetrization LOT.{u} (· ≤ ·)` is the poset `P` of
bi-embeddability classes. A class automorphism of `P` (GBC) is modelled by an order isomorphism
`f : LOP.{u} ≃o LOP.{u}` (a function between types in `Type (u+1)`).

Main result `sigmaScattered_invariant`: if `f` fixes the class of every ordinal `o.ToType` and of
every reverse ordinal `(o.ToType)ᵒᵈ` (hypothesis (N) of the report, `FixesOrdinals f`), then
`f` maps the σ-scattered classes exactly onto the σ-scattered classes.

Inputs: Laver's theorem (`Laver.sigmaScattered_wqo`) and the Galvin embedding theorem
(`Laver.galvin_embed`), both kernel-checked in `LOEmb/Laver`.
-/

universe u

namespace LOEmb.Round14

open Laver LOEmb Cardinal

/-- Bundled linear orders in `Type u`. -/
structure LOT : Type (u + 1) where
  carrier : Type u
  [str : LinearOrder carrier]

attribute [instance] LOT.str

/-- Embeddability preorder on bundled linear orders. -/
instance : Preorder LOT.{u} where
  le A B := Emb A.carrier B.carrier
  le_refl A := Emb.refl A.carrier
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

theorem LOT.le_def {A B : LOT.{u}} : A ≤ B ↔ Emb A.carrier B.carrier := Iff.rfl

/-- The poset `P` of bi-embeddability classes of linear orders in `Type u`. -/
abbrev LOP : Type (u + 1) := Antisymmetrization LOT.{u} (· ≤ ·)

/-- The class of a linear order. -/
def LOP.mk (L : Type u) [LinearOrder L] : LOP.{u} := toAntisymmetrization (· ≤ ·) (⟨L⟩ : LOT.{u})

/-- A chosen representative of a class. -/
noncomputable abbrev LOP.rep (p : LOP.{u}) : Type u := (ofAntisymmetrization (· ≤ ·) p).carrier

theorem LOP.mk_le_mk {L M : Type u} [LinearOrder L] [LinearOrder M] :
    LOP.mk L ≤ LOP.mk M ↔ Emb L M :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem LOP.le_iff (p q : LOP.{u}) : p ≤ q ↔ Emb p.rep q.rep := by
  calc p ≤ q ↔ toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) p) ≤
        toAntisymmetrization (· ≤ ·) (ofAntisymmetrization (· ≤ ·) q) := by
          rw [toAntisymmetrization_ofAntisymmetrization, toAntisymmetrization_ofAntisymmetrization]
    _ ↔ _ := toAntisymmetrization_le_toAntisymmetrization_iff

theorem LOP.mk_rep (p : LOP.{u}) : LOP.mk p.rep = p :=
  toAntisymmetrization_ofAntisymmetrization _ p

theorem LOP.mk_le_iff {L : Type u} [LinearOrder L] (p : LOP.{u}) :
    LOP.mk L ≤ p ↔ Emb L p.rep := by
  conv_lhs => rw [← LOP.mk_rep p]
  exact LOP.mk_le_mk

theorem LOP.le_mk_iff {L : Type u} [LinearOrder L] (p : LOP.{u}) :
    p ≤ LOP.mk L ↔ Emb p.rep L := by
  conv_lhs => rw [← LOP.mk_rep p]
  exact LOP.mk_le_mk

/-- σ-scatteredness of a class (well defined: it is embedding-hereditary). -/
def LOP.SigmaScat (p : LOP.{u}) : Prop := SigmaScattered p.rep

theorem LOP.sigmaScat_of_le {p q : LOP.{u}} (h : p ≤ q) (hq : q.SigmaScat) : p.SigmaScat :=
  SigmaScattered.of_emb ((LOP.le_iff p q).1 h) hq

theorem LOP.sigmaScat_mk {L : Type u} [LinearOrder L] :
    (LOP.mk L).SigmaScat ↔ SigmaScattered L :=
  ⟨fun h => SigmaScattered.of_emb (LOP.mk_le_iff _ |>.1 le_rfl) h,
   fun h => SigmaScattered.of_emb (LOP.le_mk_iff _ |>.1 le_rfl) h⟩

/-- Hypothesis (N): `f` fixes every ordinal and every reverse ordinal. -/
def FixesOrdinals (f : LOP.{u} ≃o LOP.{u}) : Prop :=
  ∀ o : Ordinal.{u}, f (LOP.mk o.ToType) = LOP.mk o.ToType ∧
    f (LOP.mk (o.ToType)ᵒᵈ) = LOP.mk (o.ToType)ᵒᵈ

theorem FixesOrdinals.symm {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    FixesOrdinals f.symm := fun o =>
  ⟨(f.symm_apply_eq).2 (hf o).1.symm, (f.symm_apply_eq).2 (hf o).2.symm⟩

/-- Laver: the strict embeddability order on σ-scattered classes is well-founded. -/
theorem wellFounded_sigmaScat :
    WellFounded (fun p q : {p : LOP.{u} // p.SigmaScat} => p.1 < q.1) := by
  have hw : WellQuasiOrdered (fun p q : {p : LOP.{u} // p.SigmaScat} => p.1 ≤ q.1) := by
    intro g
    obtain ⟨m, n, hmn, h⟩ := sigmaScattered_wqo.{u}
      (fun n => ⟨LinOrd.of (g n).1.rep, (g n).2⟩)
    exact ⟨m, n, hmn, (LOP.le_iff _ _).2 h⟩
  have : IsPreorder {p : LOP.{u} // p.SigmaScat} (fun p q => p.1 ≤ q.1) :=
    { refl := fun p => le_refl p.1, trans := fun _ _ _ h₁ h₂ => le_trans h₁ h₂ }
  refine Subrelation.wf (fun {p q} h => ?_) (WellQuasiOrdered.wellFounded hw)
  exact ⟨h.le, not_le_of_gt h⟩

/-- The core step (Theorem 20.5(i), proof steps 1–6): under (N), `f` maps σ-scattered classes
to σ-scattered classes. -/
theorem sigmaScat_map (f : LOP.{u} ≃o LOP.{u}) (hf : FixesOrdinals f) (p : LOP.{u})
    (hp : p.SigmaScat) : (f p).SigmaScat := by
  by_contra hfp
  -- Step 1: a minimal bad class.
  obtain ⟨⟨x, hxS⟩, hxbad, hmin⟩ := wellFounded_sigmaScat.has_min
    {q : {p : LOP.{u} // p.SigmaScat} | ¬ (f q.1).SigmaScat} ⟨⟨p, hp⟩, hfp⟩
  have hxbad' : ¬ (f x).SigmaScat := hxbad
  -- Step 2: every class strictly below `f x` is σ-scattered.
  have hbelow : ∀ v, v < f x → v.SigmaScat := by
    intro v hv
    have h1 : f.symm v < x := by
      have : f (f.symm v) < f x := by rwa [f.apply_symm_apply]
      exact f.lt_iff_lt.1 this
    have h2 : (f.symm v).SigmaScat := LOP.sigmaScat_of_le h1.le hxS
    by_contra hv'
    exact hmin ⟨f.symm v, h2⟩ (show ¬ (f (f.symm v)).SigmaScat by rwa [f.apply_symm_apply]) h1
  set Y : Type u := (f x).rep with hYdef
  set X : Type u := x.rep with hXdef
  have hY : ¬ SigmaScattered Y := hxbad'
  have hminY : ∀ (Z : Type u) [LinearOrder Z], Emb Z Y → ¬ SigmaScattered Z → Emb Y Z := by
    intro Z _ hZY hZ
    by_contra hYZ
    have hle : LOP.mk Z ≤ f x := (LOP.mk_le_iff _).2 hZY
    have hnle : ¬ f x ≤ LOP.mk Z := fun h => hYZ ((LOP.le_mk_iff _).1 h)
    exact hZ (LOP.sigmaScat_mk.1 (hbelow _ (lt_of_le_not_ge hle hnle)))
  -- Step 3: Lemmas 20.3 and 20.4.
  obtain ⟨E, _, _, _, hEY, _, hEint⟩ := exists_dense_suborder Y hY hminY
  have hq : Emb ℚ Y := by
    by_contra h
    exact hY (Scattered.sigmaScattered h)
  have hrich := rich_of_suborder hq hEint
  -- Step 4: `X ∈ Cls α β`, using (N), then Galvin.
  have hcls : Cls (alphaC Y) (betaC Y) X := by
    refine ⟨hxS, fun h => ?_, fun h => ?_⟩
    · apply not_emb_alphaC (y := Y)
      have h1 : LOP.mk ((alphaC Y).ord.ToType)ᵒᵈ ≤ x := (LOP.mk_le_iff _).2 h
      have h2 := f.monotone h1
      rw [(hf _).2] at h2
      exact (LOP.mk_le_iff _).1 h2
    · apply not_emb_betaC (y := Y)
      have h1 : LOP.mk (betaC Y).ord.ToType ≤ x := (LOP.mk_le_iff _).2 h
      have h2 := f.monotone h1
      rw [(hf _).1] at h2
      exact (LOP.mk_le_iff _).1 h2
  have hXY : Emb X Y :=
    (galvin_embed (aleph0_le_alphaC hq) (aleph0_le_betaC hq) hrich X hcls).trans hEY
  -- Step 5: `x < f x`.
  have hlt : x < f x := by
    refine lt_of_le_not_ge ((LOP.le_iff _ _).2 hXY) (fun h => hxbad' ?_)
    exact LOP.sigmaScat_of_le h hxS
  -- Step 6: the descending chain `x > f⁻¹ x > f⁻² x > ⋯`.
  have hstep : ∀ n : ℕ, f.symm^[n + 1] x < f.symm^[n] x := by
    intro n
    induction n with
    | zero =>
      have : f.symm x < f.symm (f x) := f.symm.lt_iff_lt.2 hlt
      simpa using this
    | succ n ih =>
      have h := f.symm.lt_iff_lt.2 ih
      simp only [Function.iterate_succ_apply'] at h ⊢
      exact h
  have hanti : Antitone (fun n => f.symm^[n] x) := antitone_nat_of_succ_le (fun n => (hstep n).le)
  have hS : ∀ n, (f.symm^[n] x).SigmaScat := fun n =>
    LOP.sigmaScat_of_le (hanti (Nat.zero_le n)) hxS
  obtain ⟨⟨m, hmS⟩, ⟨n, hn⟩, hmin'⟩ := wellFounded_sigmaScat.has_min
    (Set.range (fun n => (⟨f.symm^[n] x, hS n⟩ : {p : LOP.{u} // p.SigmaScat}))) ⟨_, 0, rfl⟩
  have hm : f.symm^[n] x = m := congrArg Subtype.val hn
  exact hmin' ⟨_, hS (n + 1)⟩ ⟨n + 1, rfl⟩ (show f.symm^[n + 1] x < m from hm ▸ hstep n)

/-- **Theorem 20.5(i)** (formal version). Let `f` be an order automorphism of the
bi-embeddability poset `P` of linear orders in `Type u` that fixes the class of every ordinal
and of every reverse ordinal (hypothesis (N)). Then `f` preserves and reflects
σ-scatteredness. -/
theorem sigmaScattered_invariant (f : LOP.{u} ≃o LOP.{u}) (hf : FixesOrdinals f)
    (p : LOP.{u}) : (f p).SigmaScat ↔ p.SigmaScat := by
  refine ⟨fun h => ?_, sigmaScat_map f hf p⟩
  have := sigmaScat_map f.symm hf.symm (f p) h
  rwa [f.symm_apply_apply] at this

/-- Theorem 20.5(i), image form: `f[M] = M`. -/
theorem image_sigmaScat (f : LOP.{u} ≃o LOP.{u}) (hf : FixesOrdinals f) :
    f '' {p | p.SigmaScat} = {p | p.SigmaScat} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (sigmaScattered_invariant f hf p).2 hp
  · intro hq
    refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
    change (f.symm q).SigmaScat
    rw [← sigmaScattered_invariant f hf, f.apply_symm_apply]
    exact hq

/-- Theorem 20.5(i), concrete form: for a linear order `L` in `Type u`, `L` is σ-scattered iff
any (equivalently, every) representative of `f [L]` is. -/
theorem sigmaScattered_iff_of_fixesOrdinals (f : LOP.{u} ≃o LOP.{u}) (hf : FixesOrdinals f)
    (L : Type u) [LinearOrder L] : SigmaScattered (f (LOP.mk L)).rep ↔ SigmaScattered L :=
  (sigmaScattered_invariant f hf (LOP.mk L)).trans LOP.sigmaScat_mk

/-! ### Reversal, and the form of (N) covering non-normalized automorphisms -/

theorem LOP.mk_eq_mk {L M : Type u} [LinearOrder L] [LinearOrder M] (h₁ : Emb L M)
    (h₂ : Emb M L) : LOP.mk L = LOP.mk M :=
  le_antisymm (LOP.mk_le_mk.2 h₁) (LOP.mk_le_mk.2 h₂)

/-- The reversal map `r` on `P`. -/
noncomputable def LOP.revf (p : LOP.{u}) : LOP.{u} := LOP.mk (p.rep)ᵒᵈ

theorem LOP.revf_mk (L : Type u) [LinearOrder L] : LOP.revf (LOP.mk L) = LOP.mk Lᵒᵈ :=
  LOP.mk_eq_mk ((LOP.le_mk_iff _).1 le_rfl).dual ((LOP.mk_le_iff _).1 le_rfl).dual

theorem LOP.revf_revf (p : LOP.{u}) : LOP.revf (LOP.revf p) = p := by
  change LOP.revf (LOP.mk (p.rep)ᵒᵈ) = p
  rw [LOP.revf_mk]
  conv_rhs => rw [← LOP.mk_rep p]
  exact LOP.mk_eq_mk (Emb.ofIso (OrderIso.dualDual _).symm) (Emb.ofIso (OrderIso.dualDual _))

/-- The reversal automorphism `r` of `P`. -/
noncomputable def LOP.rev : LOP.{u} ≃o LOP.{u} where
  toFun := LOP.revf
  invFun := LOP.revf
  left_inv := LOP.revf_revf
  right_inv := LOP.revf_revf
  map_rel_iff' := by
    intro p q
    change LOP.mk (p.rep)ᵒᵈ ≤ LOP.mk (q.rep)ᵒᵈ ↔ p ≤ q
    rw [LOP.mk_le_mk, emb_dual_iff, LOP.le_iff]

theorem LOP.rev_apply (p : LOP.{u}) : LOP.rev p = LOP.revf p := rfl

theorem LOP.sigmaScat_rev (p : LOP.{u}) : (LOP.rev p).SigmaScat ↔ p.SigmaScat := by
  rw [LOP.rev_apply, LOP.revf, LOP.sigmaScat_mk]
  exact ⟨fun h => SigmaScattered.of_emb (Emb.ofIso (OrderIso.dualDual _)) h.dual,
    fun h => h.dual⟩

/-- `f` exchanges every ordinal with its reverse. -/
def SwapsOrdinals (f : LOP.{u} ≃o LOP.{u}) : Prop :=
  ∀ o : Ordinal.{u}, f (LOP.mk o.ToType) = LOP.mk (o.ToType)ᵒᵈ ∧
    f (LOP.mk (o.ToType)ᵒᵈ) = LOP.mk o.ToType

theorem SwapsOrdinals.fixes_rev {f : LOP.{u} ≃o LOP.{u}} (hf : SwapsOrdinals f) :
    FixesOrdinals (f.trans LOP.rev) := by
  intro o
  simp only [OrderIso.trans_apply, LOP.rev_apply]
  refine ⟨?_, by rw [(hf o).2, LOP.revf_mk]⟩
  rw [(hf o).1, LOP.revf_mk]
  exact LOP.mk_eq_mk (Emb.ofIso (OrderIso.dualDual _).symm) (Emb.ofIso (OrderIso.dualDual _))

/-- **Theorem 20.5(i)**, with (N) in the form "every automorphism either fixes all ordinals and
reverse ordinals or exchanges each with its reverse" (the content of `reduction:Pnorm` plus
`f(ω) ∈ {ω, ω*}`), taken as a hypothesis on `f`. -/
theorem sigmaScattered_invariant' (f : LOP.{u} ≃o LOP.{u})
    (hf : FixesOrdinals f ∨ SwapsOrdinals f) (p : LOP.{u}) :
    (f p).SigmaScat ↔ p.SigmaScat := by
  rcases hf with hf | hf
  · exact sigmaScattered_invariant f hf p
  · have := sigmaScattered_invariant _ hf.fixes_rev p
    rwa [OrderIso.trans_apply, LOP.sigmaScat_rev] at this

end LOEmb.Round14

