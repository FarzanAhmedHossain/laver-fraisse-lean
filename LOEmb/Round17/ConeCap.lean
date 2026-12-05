import LOEmb.Round17.Cone

/-!
# Round 17: regular caps (Lemma 22.43 for regular `κ`) and Theorem 23.29 (d) ⇒ (a)

* `emb_of_isCofinal`: for regular `κ`, `κ` embeds in each of its cofinal subsets.
* `cap_mem`, `cap_min` (22.43, ZFC, regular `κ`): if `κ ≰ X` then `κ+1 ≰ X+κ`; and
  `X+κ ≤ Z` whenever `X ≤ Z`, `κ ≤ Z`, `κ+1 ≰ Z`.
* `cap_transfer` (22.43, transfer): a normalized `f` satisfies `f(x)+κ ≤ f(x+κ)`.
* `RBR_of_cone` (23.29 (d) ⇒ (a)) and `tfae_23_29`.
* `BR_of_fixes_cone`, `fixes_of_cone` (23.30(ii), first bullets of 23.36).
-/

universe u

namespace LOEmb.Round17

open LOEmb LOEmb.Round14 LOEmb.Round15 Sum Ordinal Cardinal

/-! ### Regular cardinals: cofinal subsets -/

theorem isCofinal_of_upper {L : Type u} [LinearOrder L] {F : Set L} (hF : IsUpperSet F)
    (hne : F.Nonempty) : IsCofinal F := by
  obtain ⟨f, hf⟩ := hne
  intro k
  exact ⟨max k f, hF (le_max_right _ _) hf, le_max_left _ _⟩

/-- For regular `κ`, the well-order `κ` embeds in each of its cofinal subsets. -/
theorem emb_of_isCofinal {κ : Cardinal.{u}} (hκ : κ.IsRegular) (I : Set κ.ord.ToType)
    (hI : IsCofinal I) : Emb κ.ord.ToType I := by
  have h1 : κ ≤ #I := by
    have := Order.cof_le hI
    rwa [Ordinal.cof_toType, hκ.cof_ord] at this
  have h2 : κ.ord ≤ typeLT I := by
    by_contra h
    rw [not_le, Cardinal.lt_ord, Ordinal.card_type] at h
    exact absurd h1 (not_le.2 h)
  obtain ⟨e⟩ := nonempty_iso_toType I
  have h3 : Emb κ.ord.ToType (typeLT I).ToType := LOP.mk_le_mk.1 (phi_le_phi.2 h2)
  exact h3.trans (Emb.ofIso e.symm)

theorem not_emb_Iio {L : Type u} [LinearOrder L] [WellFoundedLT L] (k : L) :
    ¬ Emb L (Set.Iio k) := by
  rintro ⟨h⟩
  have hm : StrictMono (fun x => (h x : L)) := fun a b hab => h.strictMono hab
  have h1 : k ≤ (h k : L) := hm.le_apply
  exact absurd (h k).2 (not_lt.2 h1)

theorem card_lt_of_not_emb {κ : Cardinal.{u}} {X : Type u} [LinearOrder X] (h : Emb κ.ord.ToType X) :
    κ ≤ #X := by
  obtain ⟨e⟩ := h
  have := Cardinal.mk_le_of_injective e.injective
  rwa [Cardinal.mk_ord_toType] at this

/-! ### Lemma 22.43 for regular `κ` (ZFC) -/

section Cap

variable {κ : Cardinal.{u}} (hκ : κ.IsRegular)
include hκ

/-- **22.43, membership.** If `κ ≰ X` then `κ + 1 ≰ X + κ`. -/
theorem cap_mem {X : Type u} [LinearOrder X] (hX : ¬ Emb κ.ord.ToType X) :
    ¬ Emb (κ.ord.ToType ⊕ₗ PUnit.{u + 1}) (X ⊕ₗ κ.ord.ToType) := by
  rintro ⟨e⟩
  let e' : κ.ord.ToType ↪o X ⊕ₗ κ.ord.ToType := (inlEmb _ _).trans e
  have hlt : ∀ k, e' k < e (toLex (inr PUnit.unit)) := fun k =>
    e.strictMono (Lex.inl_lt_inr _ _)
  rcases inl_or_inr (e (toLex (inr PUnit.unit))) with ⟨x0, hx0⟩ | ⟨k1, hk1⟩
  · apply hX
    apply emb_left_of_trace_empty e'
    refine Set.eq_empty_iff_forall_notMem.2 fun k ⟨c, hc⟩ => ?_
    have := hlt k
    rw [hc, hx0] at this
    exact absurd this (by simp)
  · by_cases hT : trace e' = ∅
    · exact hX (emb_left_of_trace_empty e' hT)
    have hcof := isCofinal_of_upper (isUpperSet_trace e') (Set.ne_empty_iff_nonempty.1 hT)
    have h1 := emb_of_isCofinal hκ _ hcof
    have h2 : Emb (trace e') (Set.Iio k1) := by
      refine Emb.ofStrictMono (fun z => ⟨Classical.choose z.2, ?_⟩) ?_
      · have := hlt z
        rw [Classical.choose_spec z.2, hk1] at this
        exact Lex.inr_lt_inr_iff.1 this
      · intro z z' hzz'
        have := e'.strictMono (show (z : κ.ord.ToType) < z' from hzz')
        rw [Classical.choose_spec z.2, Classical.choose_spec z'.2] at this
        exact (Lex.inr_lt_inr_iff.1 this : Classical.choose z.2 < Classical.choose z'.2)
    exact not_emb_Iio k1 (h1.trans h2)

/-- **22.43, minimality.** If `κ ≰ X`, `X ≤ Z`, `κ ≤ Z` and `κ + 1 ≰ Z`, then `X + κ ≤ Z`. -/
theorem cap_min {X Z : Type u} [LinearOrder X] [LinearOrder Z] (hX : ¬ Emb κ.ord.ToType X)
    (hXZ : Emb X Z) (hKZ : Emb κ.ord.ToType Z)
    (hZ : ¬ Emb (κ.ord.ToType ⊕ₗ PUnit.{u + 1}) Z) : Emb (X ⊕ₗ κ.ord.ToType) Z := by
  classical
  obtain ⟨a⟩ := hXZ
  obtain ⟨b⟩ := hKZ
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  -- (A) no point of `X` lies above all of `K`
  have hA : ∀ x, ∃ k, a x < b k := by
    intro x
    by_contra hx
    push Not at hx
    apply hZ
    refine Emb.ofStrictMono (fun z => Sum.elim (fun k => b k) (fun _ => a x) (ofLex z)) ?_
    intro z z' hzz'
    rcases inl_or_inr z with ⟨k, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases inl_or_inr z' with ⟨k', rfl⟩ | ⟨u', rfl⟩
    · exact b.strictMono (Lex.inl_lt_inl_iff.1 hzz')
    · obtain ⟨k'', hk''⟩ := exists_gt k
      exact (b.strictMono hk'').trans_le (hx k'')
    · exact absurd hzz' (by simp)
    · exact absurd (Lex.inr_lt_inr_iff.1 hzz') (by simp)
  -- (B) some point of `K` lies above all of `X`
  have hB : ∃ k0, ∀ x, a x < b k0 := by
    by_contra hno
    push Not at hno
    let S : X → Set κ.ord.ToType := fun x => {k | a x < b k}
    let ψ : X → κ.ord.ToType := fun x => WellFoundedLT.min (S x) (hA x)
    have hψ : ∀ x, a x < b (ψ x) := fun x => WellFounded.min_mem wellFounded_lt (S x) (hA x)
    have hψmono : ∀ x x', x ≤ x' → ψ x ≤ ψ x' := by
      intro x x' hxx'
      exact WellFoundedLT.min_le (s := S x) (lt_of_le_of_lt (a.monotone hxx') (hψ x'))
    have hcof : IsCofinal (Set.range ψ) := by
      intro k
      obtain ⟨x, hx⟩ := hno k
      refine ⟨ψ x, ⟨x, rfl⟩, ?_⟩
      exact (b.lt_iff_lt.1 (lt_of_le_of_lt hx (hψ x))).le
    have h1 := emb_of_isCofinal hκ _ hcof
    have h2 : Emb (Set.range ψ) X := by
      refine Emb.ofStrictMono (fun i => Classical.choose i.2) ?_
      intro i i' hii'
      by_contra hle
      rw [not_lt] at hle
      have := hψmono _ _ hle
      rw [Classical.choose_spec i.2, Classical.choose_spec i'.2] at this
      exact absurd hii' (not_lt.2 this)
    exact hX (h1.trans h2)
  obtain ⟨k0, hk0⟩ := hB
  -- (C) `X + K_{≥k0}` embeds, and `K ≤ K_{≥k0}`
  have hcof : IsCofinal (Set.Ici k0) := isCofinal_of_upper (IsUpperSet.Ici k0)
    ⟨k0, Set.mem_Ici.2 le_rfl⟩
  obtain ⟨c⟩ := emb_of_isCofinal hκ _ hcof
  refine Emb.ofStrictMono (fun z => Sum.elim (fun x => a x) (fun k => b (c k)) (ofLex z)) ?_
  intro z z' hzz'
  rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases inl_or_inr z' with ⟨x', rfl⟩ | ⟨k', rfl⟩
  · exact a.strictMono (Lex.inl_lt_inl_iff.1 hzz')
  · exact (hk0 x).trans_le (b.monotone (c k').2)
  · exact absurd hzz' (by simp)
  · exact b.strictMono (c.strictMono (Lex.inr_lt_inr_iff.1 hzz'))

end Cap

/-! ### Transfer to automorphisms -/

theorem padd_mk_left (L : Type u) [LinearOrder L] (q : LOP.{u}) :
    padd (LOP.mk L) q = LOP.mk (L ⊕ₗ q.rep) := by
  conv_lhs => rw [← LOP.mk_rep q]
  exact padd_mk _ _

theorem phi_le_iff (o : Ordinal.{u}) (p : LOP.{u}) : phi o ≤ p ↔ Emb o.ToType p.rep :=
  LOP.mk_le_iff p

/-- The class of `κ + 1`, as a sum. -/
theorem fix_succ_cap {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (o : Ordinal.{u}) :
    f (LOP.mk (o.ToType ⊕ₗ PUnit.{u + 1})) = LOP.mk (o.ToType ⊕ₗ PUnit.{u + 1}) := by
  rw [mk_eq_phi]
  exact (hf _).1

/-- **22.43, transfer.** If `f` fixes all ordinals and `κ ≰ x` (`κ` regular), then
`f(x) + κ ≤ f(x + κ)`. -/
theorem cap_transfer {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (x : LOP.{u}) (hx : ¬ phi κ.ord ≤ x) :
    padd (f x) (phi κ.ord) ≤ f (padd x (phi κ.ord)) := by
  set s := LOP.mk (κ.ord.ToType ⊕ₗ PUnit.{u + 1})
  have hfs : f s = s := fix_succ_cap hf _
  have hfsymm_s : f.symm s = s := (f.symm_apply_eq).2 hfs.symm
  have hfK : f (phi κ.ord) = phi κ.ord := (hf _).1
  have hfK' : f.symm (phi κ.ord) = phi κ.ord := (f.symm_apply_eq).2 hfK.symm
  have hmem : ¬ s ≤ padd x (phi κ.ord) := by
    rw [padd_phi, LOP.mk_le_mk]
    exact cap_mem hκ (fun h => hx ((phi_le_iff _ _).2 h))
  have hfx : ¬ phi κ.ord ≤ f x := by
    intro h
    have := f.symm.monotone h
    rw [hfK', OrderIso.symm_apply_apply] at this
    exact hx this
  have hz1 : f x ≤ f (padd x (phi κ.ord)) := f.monotone (le_padd_left _ _)
  have hz2 : phi κ.ord ≤ f (padd x (phi κ.ord)) := by
    calc phi κ.ord = f (phi κ.ord) := hfK.symm
      _ ≤ _ := f.monotone (le_padd_right _ _)
  have hz3 : ¬ s ≤ f (padd x (phi κ.ord)) := by
    intro h
    have := f.symm.monotone h
    rw [hfsymm_s, OrderIso.symm_apply_apply] at this
    exact hmem this
  rw [padd_phi, LOP.mk_le_iff]
  refine cap_min hκ (fun h => hfx ((phi_le_iff _ _).2 h)) ((LOP.le_iff _ _).1 hz1)
    ((phi_le_iff _ _).1 hz2) ?_
  intro h
  exact hz3 ((LOP.mk_le_iff _).2 h)

/-! ### Theorem 23.29 (d) ⇒ (a) -/

theorem mk_lex_sum_rat (C : Type u) : #(Lex (C ⊕ ULift.{u} ℚ)) = #C + ℵ₀ := by
  rw [show #(Lex (C ⊕ ULift.{u} ℚ)) = #(C ⊕ ULift.{u} ℚ) from Cardinal.mk_congr toLex.symm,
    Cardinal.mk_sum, Cardinal.mk_uLift, Cardinal.mkRat]
  simp

/-- One direction of the bracket from a fixed family `{w + ℚ : w ≥ c}`. -/
theorem le_padd_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hc : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP) (x : LOP.{u}) :
    ∃ γ : Ordinal.{u}, f x ≤ padd x (phi γ) := by
  classical
  set κ : Cardinal.{u} := Order.succ (ℵ₀ + #x.rep + #c.rep) with hκdef
  have h0 : ℵ₀ ≤ ℵ₀ + #x.rep + #c.rep := le_add_right (le_add_right le_rfl)
  have hκ : κ.IsRegular := Cardinal.isRegular_succ h0
  have hxκ : #x.rep < κ :=
    Order.lt_succ_of_le ((le_add_self : #x.rep ≤ ℵ₀ + #x.rep).trans le_self_add)
  have hcκ : #c.rep + ℵ₀ < κ := by
    apply Order.lt_succ_of_le
    rw [add_comm (#c.rep)]
    exact add_le_add (le_self_add : ℵ₀ ≤ ℵ₀ + #x.rep) le_rfl
  have hx : ¬ phi κ.ord ≤ x := by
    intro h
    exact absurd (card_lt_of_not_emb ((phi_le_iff _ _).1 h)) (not_le.2 hxκ)
  set K := κ.ord.ToType
  set w := padd (padd x (phi κ.ord)) c
  have hz : f (padd w ratP) = padd w ratP := hc w (le_padd_right _ _)
  have h1 : padd (f x) (phi κ.ord) ≤ padd w ratP := by
    refine (cap_transfer hf hκ x hx).trans ?_
    rw [← hz]
    exact f.monotone ((le_padd_left _ c).trans (le_padd_left w ratP))
  have hw : padd w ratP = LOP.mk (((x.rep ⊕ₗ K) ⊕ₗ c.rep) ⊕ₗ ULift.{u} ℚ) := by
    simp only [w, ratP]
    rw [padd_phi, padd_mk_left, padd_mk]
  rw [hw, padd_phi, LOP.mk_le_mk] at h1
  obtain ⟨e0⟩ := h1
  let e : (f x).rep ⊕ₗ K ↪o (x.rep ⊕ₗ K) ⊕ₗ (c.rep ⊕ₗ ULift.{u} ℚ) :=
    e0.trans (OrderIso.sumLexAssoc _ _ _).toOrderEmbedding
  have hT : trace e = ∅ := by
    by_contra hT
    obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.1 hT
    let F : Set K := {k | toLex (inr k) ∈ trace e}
    have hFu : IsUpperSet F := fun k k' hkk' hk =>
      isUpperSet_trace e (Lex.inr_le_inr_iff.2 hkk') hk
    have : Nonempty K := by
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]; exact hκ.ne_zero
    have hFne : F.Nonempty := by
      rcases inl_or_inr t with ⟨y, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Classical.arbitrary K, isUpperSet_trace e (Lex.inl_le_inr _ _) ht⟩
      · exact ⟨k, ht⟩
    have h1 := emb_of_isCofinal hκ F (isCofinal_of_upper hFu hFne)
    have h2 : Emb F (trace e) :=
      Emb.ofStrictMono (fun k => ⟨toLex (inr (k : K)), k.2⟩)
        (fun _ _ h => Lex.inr_lt_inr_iff.2 h)
    have h3 := card_lt_of_not_emb ((h1.trans h2).trans (emb_trace e))
    rw [mk_lex_sum_rat] at h3
    exact absurd h3 (not_le.2 hcκ)
  have h4 : Emb (f x).rep (x.rep ⊕ₗ K) := emb_sum_left.trans (emb_left_of_trace_empty e hT)
  exact ⟨κ.ord, by rw [padd_phi, LOP.le_mk_iff]; exact h4⟩

/-- **Theorem 23.29 (d) ⇒ (a).** A normalized `f` fixing every `w + ℚ` with `w ≥ c` is
R-bracket-rigid. -/
theorem RBR_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hc : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP) : RBR f := by
  have hc' : ∀ w, c ≤ w → f.symm (padd w ratP) = padd w ratP := fun w hw =>
    (f.symm_apply_eq).2 (hc w hw).symm
  intro x
  refine ⟨le_padd_of_cone hf c hc x, ?_⟩
  have := le_padd_of_cone hf.symm c hc' (f x)
  rwa [OrderIso.symm_apply_apply] at this

/-- **Theorem 23.29.** For a normalized `f` the following are equivalent:
(a) `f` is R-bracket-rigid; (b) `f` fixes every R-open class; (c) `f(x + ℚ) = x + ℚ` for all
`x`; (d) for some `c`, `f(w + ℚ) = w + ℚ` for all `w ≥ c`. -/
theorem tfae_23_29 {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    List.TFAE [RBR f, ∀ x, ROpenP x → f x = x, ∀ x, f (padd x ratP) = padd x ratP,
      ∃ c, ∀ w, c ≤ w → f (padd w ratP) = padd w ratP] := by
  tfae_have 1 → 2 := fun h x hx => h.fix_ROpen hx
  tfae_have 2 → 3 := fun h x => h _ (ROpenP_padd_rat x)
  tfae_have 3 → 4 := fun h => ⟨LOP.mk PEmpty, fun w _ => h w⟩
  tfae_have 4 → 1 := fun ⟨c, hc⟩ => RBR_of_cone hf c hc
  tfae_finish

/-! ### Mirror and the cone (23.30(ii), 23.36) -/

theorem rev_ratP : LOP.rev ratP.{u} = ratP := by
  rw [LOP.rev_apply, ratP, LOP.revf_mk]
  apply LOP.mk_eq_mk
  · exact Emb.ofStrictMono (fun q => ULift.up (-(OrderDual.ofDual q).down))
      (fun a b h => by
        show -(OrderDual.ofDual a).down < -(OrderDual.ofDual b).down
        exact neg_lt_neg h)
  · exact Emb.ofStrictMono (fun q => OrderDual.toDual (ULift.up (-q.down)))
      (fun a b h => by
        show -b.down < -a.down
        exact neg_lt_neg h)

theorem fixesOrdinals_conjRev {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    FixesOrdinals (conjRev f) := by
  intro o
  constructor
  · change conjRev f (phi o) = phi o
    rw [conjRev_apply, rev_phi]
    change LOP.rev (f (LOP.mk (o.ToType)ᵒᵈ)) = phi o
    rw [(hf o).2]
    exact rev_psi o
  · change conjRev f (psi o) = psi o
    rw [conjRev_apply, rev_psi]
    change LOP.rev (f (LOP.mk o.ToType)) = psi o
    rw [(hf o).1]
    exact rev_phi o

/-- **Theorem 23.29, mirror (d) ⇒ (a).** A normalized `f` fixing every `ℚ + w` with `w ≥ c` is
L-bracket-rigid. -/
theorem LBR_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hc : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) : LBR f := by
  rw [lbr_iff_rbr_conj]
  refine RBR_of_cone (fixesOrdinals_conjRev hf) (LOP.rev c) fun w hw => ?_
  rw [conjRev_apply, rev_padd, rev_ratP, hc _ (by
    have := LOP.rev.monotone hw
    rwa [rev_rev] at this), rev_padd, rev_rev, rev_ratP]

/-- **Corollary 23.30(ii).** A normalized `f` fixing every `w + ℚ` and every `ℚ + w` with `w ≥ c`
is bracket-rigid. -/
theorem BR_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hR : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP)
    (hL : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) : BR f :=
  ⟨RBR_of_cone hf c hR, LBR_of_cone hf c hL⟩

/-- **Theorem 23.36 (first bullets; GBC).** A normalized `f` fixing a cone `{z : z ≥ c}` is
bracket-rigid, hence fixes every R-open and L-open class, every `x` with `x + ω ≤ x` or
`ω* + x ≤ x`, every additively idempotent class, and every `v + β` (`v` R-open) and `β* + w`
(`w` L-open). -/
theorem BR_of_fixes_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (c : LOP.{u})
    (hc : ∀ z, c ≤ z → f z = z) : BR f :=
  BR_of_cone hf c (fun _ hw => hc _ (hw.trans (le_padd_left _ _)))
    (fun _ hw => hc _ (hw.trans (le_padd_right _ _)))

/-- **Corollary 23.31.** If normalized `f, g` agree on `{w + ℚ : w ≥ c}`, they agree on every
R-open class and on every `v + β` with `v` R-open and `β` an ordinal. -/
theorem agree_of_agree_cone {f g : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    (hg : FixesOrdinals g) (c : LOP.{u})
    (h : ∀ w, c ≤ w → f (padd w ratP) = g (padd w ratP)) :
    (∀ x, ROpenP x → f x = g x) ∧
      ∀ v, ROpenP v → ∀ β : Ordinal.{u}, f (padd v (phi β)) = g (padd v (phi β)) := by
  let k := f.trans g.symm
  have hk : FixesOrdinals k := fun o => by
    refine ⟨?_, ?_⟩
    · change g.symm (f _) = _
      rw [(hf o).1, (g.symm_apply_eq).2 (hg o).1.symm]
    · change g.symm (f _) = _
      rw [(hf o).2, (g.symm_apply_eq).2 (hg o).2.symm]
  have hkc : ∀ w, c ≤ w → k (padd w ratP) = padd w ratP := fun w hw => by
    change g.symm (f _) = _
    rw [h w hw, OrderIso.symm_apply_apply]
  have hR : RBR k := RBR_of_cone hk c hkc
  have key : ∀ y, k y = y → f y = g y := fun y hy => by
    change g.symm (f y) = y at hy
    have := congrArg g hy
    rwa [OrderIso.apply_symm_apply] at this
  exact ⟨fun x hx => key x (hR.fix_ROpen hx), fun v hv β => key _ (hR.fix_tail hv β)⟩

end LOEmb.Round17
