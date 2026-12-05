import LOEmb.Round15.Normalization

/-!
# Round 17: Theorem 20.5(ii) — σ-scatteredness invariance in `P_{ω₁}`

`P1.{u}` is the subposet of `LOP.{u}` (`P`, Round 14) of classes of orders of cardinality `ℵ₁`
(cardinality is a `≡`-invariant, `LOP.card`). An automorphism of `P_{ω₁}` is an order isomorphism
`f : P1 ≃o P1`.

Main result `P1.sigmaScattered_invariant`: if `f` maps `{[ω₁], [ω₁*]}` onto itself (the
conclusion of `thm:pkappa:H` for `κ = ω₁`, taken here as the hypothesis `P1.MapsPair f`; it is
not formalized), then `f` preserves and reflects σ-scatteredness. The proof is that of
Theorem 20.5(ii) of the report (= Theorem 21.37 for `κ = ω₁`), on top of the kernel-checked
Laver bqo theorem (`wellFounded_sigmaScat`), Lemmas 20.3/20.4 (`exists_dense_suborder`,
`rich_of_suborder`) and Galvin's theorem (`galvin_embed`).
-/

universe u

namespace LOEmb.Round17

open LOEmb Laver Cardinal Ordinal LOEmb.Round14

/-! ## Cardinality of a class -/

theorem card_eq_of_equi {L M : Type u} [LinearOrder L] [LinearOrder M] (e : Equi L M) :
    #L = #M := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := e
  exact le_antisymm (Cardinal.mk_le_of_injective f.injective)
    (Cardinal.mk_le_of_injective g.injective)

/-- The cardinality of (any representative of) a class. -/
noncomputable def LOP.card (p : LOP.{u}) : Cardinal.{u} := #p.rep

theorem LOP.card_mk (L : Type u) [LinearOrder L] : LOP.card (LOP.mk L) = #L :=
  card_eq_of_equi ⟨(LOP.le_mk_iff _).1 le_rfl, (LOP.mk_le_iff _).1 le_rfl⟩

theorem LOP.card_rev (p : LOP.{u}) : LOP.card (LOP.rev p) = LOP.card p := by
  rw [LOP.rev_apply, LOP.revf, LOP.card_mk]
  rfl

/-! ## The poset `P_{ω₁}` -/

/-- `P_{ω₁}`: bi-embeddability classes of linear orders of cardinality `ℵ₁`. -/
abbrev P1 : Type (u + 1) := {p : LOP.{u} // LOP.card p = ℵ₁}

/-- The class `[ω₁]`. -/
noncomputable def P1.omega1 : P1.{u} :=
  ⟨LOP.mk (ℵ₁ : Cardinal.{u}).ord.ToType, by rw [LOP.card_mk, mk_ord_toType]⟩

/-- The class `[ω₁*]`. -/
noncomputable def P1.omega1s : P1.{u} :=
  ⟨LOP.mk ((ℵ₁ : Cardinal.{u}).ord.ToType)ᵒᵈ, by
    rw [LOP.card_mk]; exact mk_ord_toType (ℵ₁ : Cardinal.{u})⟩

/-- Hypothesis (H) of `thm:pkappa:H` for `κ = ω₁`: `f` maps `{[ω₁], [ω₁*]}` onto itself. -/
def P1.MapsPair (f : P1.{u} ≃o P1.{u}) : Prop :=
  (f P1.omega1 = P1.omega1 ∧ f P1.omega1s = P1.omega1s) ∨
    (f P1.omega1 = P1.omega1s ∧ f P1.omega1s = P1.omega1)

/-- The reversal automorphism of `P_{ω₁}`. -/
noncomputable def P1.rev : P1.{u} ≃o P1.{u} where
  toFun p := ⟨LOP.rev p.1, by rw [LOP.card_rev]; exact p.2⟩
  invFun p := ⟨LOP.rev p.1, by rw [LOP.card_rev]; exact p.2⟩
  left_inv p := Subtype.ext (LOP.revf_revf p.1)
  right_inv p := Subtype.ext (LOP.revf_revf p.1)
  map_rel_iff' := by
    intro p q
    exact LOP.rev.map_rel_iff (a := p.1) (b := q.1)

theorem P1.rev_omega1 : P1.rev P1.omega1.{u} = P1.omega1s :=
  Subtype.ext (LOP.revf_mk _)

theorem P1.rev_omega1s : P1.rev P1.omega1s.{u} = P1.omega1 := by
  apply Subtype.ext
  change LOP.revf (LOP.mk _) = LOP.mk _
  rw [LOP.revf_mk]
  exact LOP.mk_eq_mk (Emb.ofIso (OrderIso.dualDual _).symm) (Emb.ofIso (OrderIso.dualDual _))

/-! ## `β ≥ ℵ₁` for orders containing `ℚ` -/

theorem aleph1_le_betaC {y : Type u} [LinearOrder y] (hq : Emb ℚ y) : ℵ₁ ≤ betaC y := by
  by_contra h
  rw [not_le, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at h
  apply not_emb_betaC (y := y)
  have hN : #(ULift.{u} ℕ) = ℵ₀ := by simp
  have h1 : (betaC y).ord ≤ typeLT (ULift.{u} ℕ) :=
    (Cardinal.ord_le_ord.2 (hN ▸ h)).trans (ord_le_type _)
  have h2 : Emb (betaC y).ord.ToType (ULift.{u} ℕ) := (emb_iff_le_typeLT _).2 h1
  refine h2.trans (Emb.trans ?_ hq)
  exact Emb.ofStrictMono (fun n => ((n.down : ℕ) : ℚ)) (fun a b h => by
    simpa using (show a.down < b.down from h))

theorem aleph1_le_alphaC {y : Type u} [LinearOrder y] (hq : Emb ℚ y) : ℵ₁ ≤ alphaC y :=
  aleph1_le_betaC (y := yᵒᵈ) (emb_rat_dual_iff.2 hq)

/-! ## Theorem 20.5(ii) -/

/-- Laver (via Round 14): the strict order on σ-scattered members of `P_{ω₁}` is well-founded. -/
theorem P1.wellFounded_sigmaScat :
    WellFounded (fun p q : {p : P1.{u} // p.1.SigmaScat} => p.1 < q.1) :=
  Subrelation.wf (fun {_ _} h => h) (InvImage.wf (fun p : {p : P1.{u} // p.1.SigmaScat} =>
    (⟨p.1.1, p.2⟩ : {p : LOP.{u} // p.SigmaScat})) Round14.wellFounded_sigmaScat.{u})

/-- The core of Theorem 20.5(ii): a normalized automorphism of `P_{ω₁}` (fixing `[ω₁]` and
`[ω₁*]`) maps σ-scattered classes to σ-scattered classes. -/
theorem P1.sigmaScat_map (f : P1.{u} ≃o P1.{u}) (h1 : f P1.omega1 = P1.omega1)
    (h2 : f P1.omega1s = P1.omega1s) (p : P1.{u}) (hp : p.1.SigmaScat) : (f p).1.SigmaScat := by
  by_contra hfp
  -- Step 1: a minimal bad element of `P_{ω₁}`.
  obtain ⟨⟨x, hxS⟩, hxbad, hmin⟩ := P1.wellFounded_sigmaScat.has_min
    {q : {p : P1.{u} // p.1.SigmaScat} | ¬ (f q.1).1.SigmaScat} ⟨⟨p, hp⟩, hfp⟩
  have hxbad' : ¬ (f x).1.SigmaScat := hxbad
  -- Step 2: every element of `P_{ω₁}` strictly below `f x` is σ-scattered.
  have hbelow : ∀ v : P1.{u}, v < f x → v.1.SigmaScat := by
    intro v hv
    have h1' : f.symm v < x := by
      have : f (f.symm v) < f x := by rwa [f.apply_symm_apply]
      exact f.lt_iff_lt.1 this
    have h2' : (f.symm v).1.SigmaScat := LOP.sigmaScat_of_le h1'.le hxS
    by_contra hv'
    exact hmin ⟨f.symm v, h2'⟩ (by
      show ¬ (f (f.symm v)).1.SigmaScat
      simpa only [OrderIso.apply_symm_apply] using hv') h1'
  set Y : Type u := (f x).1.rep with hYdef
  set X : Type u := x.1.rep with hXdef
  have hY : ¬ SigmaScattered Y := hxbad'
  have hYc : #Y = ℵ₁ := (f x).2
  have hXc : #X = ℵ₁ := x.2
  -- The hypothesis of Lemma 20.3: non-σ-scattered suborders of `Y` have size `ℵ₁`.
  have hminY : ∀ (Z : Type u) [LinearOrder Z], Emb Z Y → ¬ SigmaScattered Z → Emb Y Z := by
    intro Z _ hZY hZ
    have hZc : #Z = ℵ₁ := by
      refine le_antisymm (hYc ▸ Cardinal.mk_le_of_injective hZY.some.injective) ?_
      by_contra hlt
      rw [not_le, ← Cardinal.succ_aleph0, Order.lt_succ_iff, Cardinal.mk_le_aleph0_iff] at hlt
      exact hZ sigmaScattered_of_countable
    let v : P1.{u} := ⟨LOP.mk Z, by rw [LOP.card_mk, hZc]⟩
    by_contra hYZ
    have hle : v ≤ f x := (LOP.mk_le_iff _).2 hZY
    have hnle : ¬ f x ≤ v := fun h => hYZ ((LOP.le_mk_iff _).1 h)
    exact hZ (LOP.sigmaScat_mk.1 (hbelow v (lt_of_le_not_ge hle hnle)))
  -- Step 3: Lemmas 20.3 and 20.4.
  obtain ⟨E, _, _, _, hEY, _, hEint⟩ := exists_dense_suborder Y hY hminY
  have hq : Emb ℚ Y := by
    by_contra h
    exact hY (Scattered.sigmaScattered h)
  have hrich := rich_of_suborder hq hEint
  -- Step 4: `X ∈ Cls α β`: `β, α ∈ {ℵ₁} ∪ (ℵ₁, ∞)`; `ℵ₁` is handled by (H), larger by size.
  have hcls : Cls (alphaC Y) (betaC Y) X := by
    refine ⟨hxS, fun h => ?_, fun h => ?_⟩
    · rcases (aleph1_le_alphaC hq).eq_or_lt with heq | hlt
      · apply not_emb_alphaC (y := Y)
        rw [← heq] at h ⊢
        have h3 : P1.omega1s ≤ x := (LOP.mk_le_iff _).2 h
        have h4 := f.monotone h3
        rw [h2] at h4
        exact (LOP.mk_le_iff _).1 h4
      · have := Cardinal.mk_le_of_injective h.some.injective
        change #((alphaC Y).ord.ToType) ≤ #X at this
        rw [mk_ord_toType, hXc] at this
        exact absurd hlt (not_lt.2 this)
    · rcases (aleph1_le_betaC hq).eq_or_lt with heq | hlt
      · apply not_emb_betaC (y := Y)
        rw [← heq] at h ⊢
        have h3 : P1.omega1 ≤ x := (LOP.mk_le_iff _).2 h
        have h4 := f.monotone h3
        rw [h1] at h4
        exact (LOP.mk_le_iff _).1 h4
      · have := Cardinal.mk_le_of_injective h.some.injective
        rw [mk_ord_toType, hXc] at this
        exact absurd hlt (not_lt.2 this)
  have hXY : Emb X Y :=
    (galvin_embed (aleph0_le_alphaC hq) (aleph0_le_betaC hq) hrich X hcls).trans hEY
  -- Step 5: `x < f x`.
  have hlt : x < f x := by
    refine lt_of_le_not_ge ((LOP.le_iff _ _).2 hXY) (fun h => hxbad' ?_)
    exact LOP.sigmaScat_of_le h hxS
  -- Step 6: the descending chain `x > f⁻¹ x > f⁻² x > ⋯` in `M ∩ P_{ω₁}`.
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
  have hS : ∀ n, (f.symm^[n] x).1.SigmaScat := fun n =>
    LOP.sigmaScat_of_le (hanti (Nat.zero_le n)) hxS
  obtain ⟨⟨m, hmS⟩, ⟨n, hn⟩, hmin'⟩ := P1.wellFounded_sigmaScat.has_min
    (Set.range (fun n => (⟨f.symm^[n] x, hS n⟩ : {p : P1.{u} // p.1.SigmaScat}))) ⟨_, 0, rfl⟩
  have hm : f.symm^[n] x = m := congrArg Subtype.val hn
  exact hmin' ⟨_, hS (n + 1)⟩ ⟨n + 1, rfl⟩ (show f.symm^[n + 1] x < m from hm ▸ hstep n)

/-- Normalized form of **Theorem 20.5(ii)**. -/
theorem P1.sigmaScattered_invariant_of_fix (f : P1.{u} ≃o P1.{u})
    (h1 : f P1.omega1 = P1.omega1) (h2 : f P1.omega1s = P1.omega1s) (p : P1.{u}) :
    (f p).1.SigmaScat ↔ p.1.SigmaScat := by
  refine ⟨fun h => ?_, P1.sigmaScat_map f h1 h2 p⟩
  have h1' : f.symm P1.omega1 = P1.omega1 := (f.symm_apply_eq).2 h1.symm
  have h2' : f.symm P1.omega1s = P1.omega1s := (f.symm_apply_eq).2 h2.symm
  have := P1.sigmaScat_map f.symm h1' h2' (f p) h
  rwa [f.symm_apply_apply] at this

/-- **Theorem 20.5(ii)** (ZFC; relative to `thm:pkappa:H` for `κ = ω₁`, taken as the hypothesis
`P1.MapsPair f`). Every automorphism of `P_{ω₁}` mapping `{[ω₁], [ω₁*]}` onto itself maps the
σ-scattered classes exactly onto the σ-scattered classes. -/
theorem P1.sigmaScattered_invariant (f : P1.{u} ≃o P1.{u}) (hH : P1.MapsPair f) (p : P1.{u}) :
    (f p).1.SigmaScat ↔ p.1.SigmaScat := by
  rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact P1.sigmaScattered_invariant_of_fix f h1 h2 p
  · have k1 : (f.trans P1.rev) P1.omega1 = P1.omega1 := by
      rw [OrderIso.trans_apply, h1, P1.rev_omega1s]
    have k2 : (f.trans P1.rev) P1.omega1s = P1.omega1s := by
      rw [OrderIso.trans_apply, h2, P1.rev_omega1]
    have := P1.sigmaScattered_invariant_of_fix (f.trans P1.rev) k1 k2 p
    rw [OrderIso.trans_apply] at this
    change (LOP.rev (f p).1).SigmaScat ↔ _ at this
    rwa [LOP.sigmaScat_rev] at this

/-- Theorem 20.5(ii), image form: `f[M ∩ P_{ω₁}] = M ∩ P_{ω₁}`. -/
theorem P1.image_sigmaScat (f : P1.{u} ≃o P1.{u}) (hH : P1.MapsPair f) :
    f '' {p | p.1.SigmaScat} = {p | p.1.SigmaScat} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (P1.sigmaScattered_invariant f hH p).2 hp
  · intro hq
    refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
    change (f.symm q).1.SigmaScat
    rw [← P1.sigmaScattered_invariant f hH, f.apply_symm_apply]
    exact hq

end LOEmb.Round17
