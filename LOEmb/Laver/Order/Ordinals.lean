import LOEmb.Laver.Order.Scattered

/-!
# Ordinals, regular cardinals and the classes `Cls α β`

Blueprint §4, B3 (`LOEmb/Laver/Order/Ordinals.lean`).

The cardinal/ordinal toolkit used by the Galvin embedding theorem and by Laver §4, and the
class `Cls α β` = {σ-scattered `L` : `α* ⋠ L`, `β ⋠ L`}. This is Laver's class of Cor. 3.4,
`{φ ∈ 𝔐 : α* ≰ φ, β ≰ φ}`, which replaces `Q^{≤ η_{αβ}}` (Galvin's types `η_{αβ}` are never
constructed in this formalization; see the blueprint §0).

Contents:
* well-orders versus `Ordinal.ToType` (`emb_toType_iff`, `wellOrder_iso_toType`, ...);
* regular cardinals: boundedness of small sets, tails, cofinal subsets;
* the shape of an ordinal (`ordinal_cases`) for Laver's "least λ" induction (Laver 4.7, Case 1);
* Laver 3.2(ii): a regular `κ` embedding into a sum embeds into the index or a summand;
* `Cls` and its closure properties (Laver 3.2(i),(ii)).

We also provide the instance `WellFoundedLT (Σₗ i, A i)` (not in Mathlib on this toolchain).
-/

universe u v w

namespace Laver

open LOEmb Cardinal Ordinal Order

/-! ## Well-foundedness of lexicographic sums -/

-- DEVIATION (helper): Mathlib on this toolchain has no `WellFoundedLT (Σₗ i, A i)` instance,
-- which `typeLT_sigma_fin_regular` needs to elaborate; we add it (with proof).
theorem sigmaLex_wf {I : Type*} [LinearOrder I] [WellFoundedLT I] (A : I → Type*)
    [∀ i, LinearOrder (A i)] [∀ i, WellFoundedLT (A i)] :
    WellFounded ((· < ·) : (Σₗ i, A i) → (Σₗ i, A i) → Prop) := by
  have h := InvImage.wf (fun x : Σₗ i, A i => (⟨(ofLex x).fst, (ofLex x).snd⟩ : Σ' i, A i))
    (WellFounded.psigma_lex (wellFounded_lt (α := I)) (fun i => wellFounded_lt (α := A i)))
  refine Subrelation.wf ?_ h
  intro a b h
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact PSigma.Lex.left _ _ h
  · exact PSigma.Lex.right _ h

instance sigmaLex_wellFoundedLT {I : Type*} [LinearOrder I] [WellFoundedLT I] (A : I → Type*)
    [∀ i, LinearOrder (A i)] [∀ i, WellFoundedLT (A i)] : WellFoundedLT (Σₗ i, A i) :=
  sigmaLex_wf A

/-! ## Ordinals and well-orders -/

section

variable {κ : Cardinal.{u}}

theorem emb_iff_le_typeLT (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}} :
    Emb o.ToType W ↔ o ≤ typeLT W := by
  constructor
  · rintro ⟨f⟩
    have := f.ltEmbedding.ordinal_type_le
    rwa [type_toType] at this
  · intro h
    rw [← type_toType o, type_le_iff'] at h
    obtain ⟨f⟩ := h
    exact ⟨OrderEmbedding.ofStrictMono f (fun a b hab => f.map_rel_iff.2 hab)⟩

theorem emb_toType_iff {o o' : Ordinal.{u}} : Emb o.ToType o'.ToType ↔ o ≤ o' := by
  rw [emb_iff_le_typeLT, type_toType]

theorem wellOrder_iso_toType (W : Type u) [LinearOrder W] [WellFoundedLT W] :
    Nonempty (W ≃o (typeLT W).ToType) := by
  have h := (type_toType (typeLT W)).symm
  rw [type_eq] at h
  obtain ⟨e⟩ := h
  exact ⟨OrderIso.ofRelIsoLT e⟩

theorem typeLT_lt_of_not_emb (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}}
    (h : ¬ Emb o.ToType W) : typeLT W < o := by
  by_contra h'
  exact h ((emb_iff_le_typeLT W).2 (not_lt.1 h'))

theorem not_emb_ord_of_mk_lt (L : Type u) [LinearOrder L] {κ : Cardinal.{u}} (h : #L < κ) :
    ¬ Emb κ.ord.ToType L ∧ ¬ Emb (κ.ord.ToType)ᵒᵈ L := by
  constructor
  · rintro ⟨f⟩
    have := Cardinal.mk_le_of_injective f.injective
    rw [mk_ord_toType] at this
    exact absurd h (not_lt.2 this)
  · rintro ⟨f⟩
    have := Cardinal.mk_le_of_injective f.injective
    change #(κ.ord.ToType) ≤ #L at this
    rw [mk_ord_toType] at this
    exact absurd h (not_lt.2 this)

private theorem mk_Iio_lt_aux {κ : Cardinal.{u}} (x : κ.ord.ToType) : #(Set.Iio x) < κ := by
  have := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at this

private theorem typeLT_eq_of_mk {κ : Cardinal.{u}} (W : Type u) [LinearOrder W] [WellFoundedLT W]
    (h1 : typeLT W ≤ κ.ord) (h2 : κ ≤ #W) : typeLT W = κ.ord := by
  refine le_antisymm h1 ?_
  calc κ.ord ≤ (#W).ord := Cardinal.ord_le_ord.2 h2
    _ ≤ typeLT W := ord_le_type _

theorem toType_ord_tail (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) :
    Nonempty (Set.Ici x ≃o κ.ord.ToType) := by
  have hI : typeLT (Set.Ici x) = κ.ord := by
    refine typeLT_eq_of_mk _ ?_ ?_
    · have := type_set_le (Set.Ici x)
      rwa [type_toType] at this
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := mk_Iio_lt_aux x
      have h2 : #(Set.univ : Set κ.ord.ToType) ≤ #(Set.Iio x) + #(Set.Ici x) := by
        rw [← Set.Iio_union_Ici (a := x)]
        exact Cardinal.mk_union_le _ _
      rw [mk_univ, mk_ord_toType] at h2
      exact absurd (h2.trans_lt (Cardinal.add_lt_of_lt hκ h1 hlt)) (lt_irrefl _)
  obtain ⟨e⟩ := wellOrder_iso_toType (Set.Ici x)
  rw [hI] at e
  exact ⟨e⟩

theorem bounded_of_mk_lt (hκ : κ.IsRegular) (s : Set κ.ord.ToType) (hs : #s < κ) :
    ∃ y, ∀ x ∈ s, x < y := by
  by_contra hne
  push Not at hne
  have hc : IsCofinal s := fun y => by
    obtain ⟨x, hx, h⟩ := hne y
    exact ⟨x, hx, h⟩
  have := Order.cof_le hc
  rw [cof_toType, hκ.cof_ord] at this
  exact absurd hs (not_lt.2 this)

theorem exists_wellOrdered_cofinal (L : Type u) [LinearOrder L] :
    ∃ C : Set L, IsCofinal C ∧ WellFoundedLT C := by
  let r := WellOrderingRel (α := L)
  refine ⟨{x | ∀ y, r y x → y < x}, ?_, ?_⟩
  · intro x
    have hne : {y : L | x ≤ y}.Nonempty := ⟨x, le_rfl⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (WellOrderingRel.isWellOrder (α := L)).wf _ hne
    refine ⟨m, fun y hy => ?_, hm⟩
    have : y ∉ {y : L | x ≤ y} := fun h => hmin y h hy
    simp only [Set.mem_ofPred_eq, not_le] at this
    exact this.trans_le hm
  · refine (Subrelation.wf ?_ (InvImage.wf (fun c : {x | ∀ y, r y x → y < x} => c.1)
      (WellOrderingRel.isWellOrder (α := L)).wf))
    intro a b hab
    rcases trichotomous_of r a.1 b.1 with h | h | h
    · exact h
    · exact absurd (Subtype.ext h ▸ hab) (lt_irrefl _)
    · exact absurd hab (not_lt.2 (a.2 b.1 h).le)

/-- The shape of an ordinal, for Laver's "least λ" induction (Laver 4.7, Case 1). -/
theorem ordinal_cases (o : Ordinal.{u}) :
    o = 0 ∨ (∃ o', o = Order.succ o') ∨ (IsSuccLimit o ∧ (o.cof).ord < o) ∨
    (∃ κ : Cardinal.{u}, κ.IsRegular ∧ o = κ.ord) := by
  rcases zero_or_succ_or_isSuccLimit o with h | ⟨o', h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨o', h.symm⟩)
  · rcases (ord_cof_le o).lt_or_eq with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨o.cof, isRegular_cof h, h'.symm⟩))

noncomputable def isoSigmaFiber {W I : Type*} [LinearOrder W] [LinearOrder I] (p : W → I)
    (hp : Monotone p) : (Σₗ i, {w // p w = i}) ≃o W :=
  StrictMono.orderIsoOfSurjective (fun x => (ofLex x).2.1)
    (by
      rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · by_contra hba
        rw [not_lt] at hba
        have : p b ≤ p a := hp hba
        rw [ha, hb] at this
        exact absurd h (not_lt.2 this)
      · exact h)
    (fun w => ⟨toLex ⟨p w, w, rfl⟩, rfl⟩)

noncomputable def sigmaLexCongr {I : Type*} [LinearOrder I] {A B : I → Type*}
    [∀ i, LinearOrder (A i)] [∀ i, LinearOrder (B i)] (e : ∀ i, A i ≃o B i) :
    (Σₗ i, A i) ≃o (Σₗ i, B i) :=
  StrictMono.orderIsoOfSurjective (fun x => toLex ⟨(ofLex x).1, e _ (ofLex x).2⟩)
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ ((e _).strictMono h))
    (by
      rintro ⟨i, b⟩
      exact ⟨toLex ⟨i, (e i).symm b⟩, congrArg (fun z => toLex (⟨i, z⟩ : Σ i, B i)) ((e i).apply_symm_apply b)⟩)

theorem toType_split_cof (o : Ordinal.{u}) (hlim : IsSuccLimit o) (hcof : (o.cof).ord < o) :
    ∃ s : (o.cof).ord.ToType → Ordinal.{u}, (∀ ξ, s ξ < o) ∧
      Nonempty (o.ToType ≃o Σₗ ξ : (o.cof).ord.ToType, (s ξ).ToType) := by
  have : NoMaxOrder o.ToType :=
    isSuccPrelimit_type_lt_iff.1 (by rw [type_toType]; exact hlim.isSuccPrelimit)
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq o.ToType
  rw [cof_toType] at hSc
  have hcard : #(o.cof).ord.ToType = #S := by rw [mk_ord_toType, hSc]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  let g : (o.cof).ord.ToType → o.ToType := fun ξ => (e ξ).1
  have hg : ∀ a, ∃ ξ, a < g ξ := by
    intro a
    obtain ⟨b, hab⟩ := exists_gt a
    obtain ⟨t, ht, hbt⟩ := hS b
    refine ⟨e.symm ⟨t, ht⟩, ?_⟩
    simp only [g, Equiv.apply_symm_apply]
    exact hab.trans_le hbt
  let p : o.ToType → (o.cof).ord.ToType := fun a =>
    wellFounded_lt.min {ξ | a < g ξ} (hg a)
  have hpg : ∀ a, a < g (p a) := fun a => wellFounded_lt.min_mem {ξ | a < g ξ} (hg a)
  have hp : Monotone p := by
    intro a b hab
    exact WellFoundedLT.min_le (hab.trans_lt (hpg b))
  let F : (o.cof).ord.ToType → Type u := fun ξ => {a // p a = ξ}
  refine ⟨fun ξ => typeLT (F ξ), ?_, ?_⟩
  · intro ξ
    have h1 : typeLT (F ξ) ≤ typeLT (Set.Iio (g ξ)) :=
      (OrderEmbedding.ofStrictMono (fun a : F ξ => (⟨a.1, by
          have := hpg a.1; rw [a.2] at this; exact this⟩ : Set.Iio (g ξ)))
        (fun a b h => h)).ltEmbedding.ordinal_type_le
    rw [type_Iio_lt] at h1
    exact h1.trans_lt (typein_lt_self _)
  · exact ⟨(isoSigmaFiber p hp).symm.trans
      (sigmaLexCongr (fun ξ => (wellOrder_iso_toType (F ξ)).some))⟩

theorem typeLT_le_ord_of_mk_Iio (S : Type u) [LinearOrder S] [WellFoundedLT S]
    (h : ∀ s : S, #(Set.Iio s) < κ) : typeLT S ≤ κ.ord := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨s, hs⟩ := typein_surj (α := S) (· < ·) hc
  have h1 : (typein (α := S) (· < ·) s).card = #{y // y < s} := card_typein s
  rw [hs, card_ord] at h1
  exact absurd (h s) (by rw [h1]; exact lt_irrefl _)

theorem typeLT_sigma_fin_regular (hκ : κ.IsRegular) (W : Type u) [LinearOrder W]
    [WellFoundedLT W] (hW : typeLT W = κ.ord) (n : W → ℕ) (hn : ∀ x, 0 < n x) :
    typeLT (Σₗ x : W, ULift.{u} (Fin (n x))) = κ.ord := by
  refine le_antisymm ?_ ?_
  · apply typeLT_le_ord_of_mk_Iio
    intro s
    have hWc : #W = κ := by rw [← card_type (α := W) (· < ·), hW, card_ord]
    have hIic : #(Set.Iic (ofLex s).1) < κ := by
      rw [← Set.insert_Iio]
      refine mk_insert_le.trans_lt (add_lt_of_lt hκ.aleph0_le ?_ (one_lt_aleph0.trans_le hκ.aleph0_le))
      have := Cardinal.mk_Iio_lt (ofLex s).1 (by rw [hWc, hW])
      rwa [hWc] at this
    let g : Set.Iio s → Σ y : Set.Iic (ofLex s).1, ULift.{u} (Fin (n y.1)) := fun p =>
      ⟨⟨(ofLex p.1).1, by
        have hp := p.2
        obtain ⟨a, b⟩ := s
        obtain ⟨⟨c, d⟩, _⟩ := p
        rcases hp with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact h.le
        · exact le_rfl⟩, (ofLex p.1).2⟩
    have hg : Function.Injective g := by
      intro p q h
      have h1 : (ofLex p.1).1 = (ofLex q.1).1 := congrArg (fun z => z.1.1) h
      have h2 := (Sigma.mk.inj h).2
      apply Subtype.ext
      exact (Sigma.ext h1 h2 : ofLex p.1 = ofLex q.1)
    refine (mk_le_of_injective hg).trans_lt ?_
    rw [mk_sigma]
    exact sum_lt_of_isRegular hκ hIic (fun i => (lt_aleph0_of_finite _).trans_le hκ.aleph0_le)
  · rw [← hW]
    exact (OrderEmbedding.ofStrictMono (fun x : W => toLex (⟨x, ⟨⟨0, hn x⟩⟩⟩ : Σ x, ULift.{u} (Fin (n x))))
      (fun a b h => Sigma.Lex.left _ _ h)).ltEmbedding.ordinal_type_le

theorem typeLT_prod_fin_lt {β : Cardinal.{u}} (hβ : ℵ₀ ≤ β) {o : Ordinal.{u}} (ho : o < β.ord)
    (k : ℕ) : typeLT (o.ToType ×ₗ ULift.{u} (Fin k)) < β.ord := by
  rw [lt_ord, card_type]
  have : #(o.ToType ×ₗ ULift.{u} (Fin k)) = #o.ToType * #(ULift.{u} (Fin k)) := by
    change #(o.ToType × ULift.{u} (Fin k)) = _
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  rw [this]
  refine mul_lt_of_lt hβ ?_ ?_
  · rw [mk_toType]; exact lt_ord.1 ho
  · exact (lt_aleph0_of_finite _).trans_le hβ

/-- Laver 3.2(ii). -/
private theorem typeLT_of_cofinal_aux (hκ : κ.IsRegular) (C : Set κ.ord.ToType) (hC : IsCofinal C) :
    typeLT C = κ.ord := by
  refine le_antisymm ?_ ?_
  · have := type_set_le C
    rwa [type_toType] at this
  · have h2 : κ ≤ #C := by
      by_contra h
      obtain ⟨y, hy⟩ := bounded_of_mk_lt hκ C (not_le.1 h)
      obtain ⟨c, hc, hyc⟩ := hC y
      exact absurd (hy c hc) (not_lt.2 hyc)
    exact (Cardinal.ord_le_ord.2 h2).trans (ord_le_type _)

theorem emb_of_subset_block {M : Type*} [LinearOrder M] {A : M → Type*}
    [∀ x, LinearOrder (A x)] (T : Set (Σₗ x, A x)) (x : M) (hT : ∀ z ∈ T, (ofLex z).1 = x) :
    Emb T (A x) := by
  have hex : ∀ z : T, ∃ a : A x, blockEmb A x a = z.1 := by
    rintro ⟨⟨i, a⟩, hz⟩
    have := hT _ hz
    simp only [ofLex] at this
    subst this
    exact ⟨a, rfl⟩
  choose h hh using hex
  refine Emb.ofStrictMono h (fun z w hzw => ?_)
  rw [← (blockEmb A x).lt_iff_lt, hh, hh]
  exact hzw

theorem emb_regular_sigma (hκ : κ.IsRegular) {M : Type u} [LinearOrder M] {A : M → Type u}
    [∀ x, LinearOrder (A x)] (h : Emb κ.ord.ToType (Σₗ x, A x)) :
    Emb κ.ord.ToType M ∨ ∃ x, Emb κ.ord.ToType (A x) := by
  obtain ⟨f⟩ := h
  let π : κ.ord.ToType → M := fun k => (ofLex (f k)).1
  have hπ : Monotone π := by
    intro a b hab
    rcases hab.lt_or_eq with hab | hab
    · rcases Sigma.lex_iff.1 (f.strictMono hab) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    · rw [hab]
  by_cases hc : ∃ x, IsCofinal {k | π k = x}
  · obtain ⟨x, hx⟩ := hc
    right
    refine ⟨x, ?_⟩
    have h1 : Emb κ.ord.ToType {k | π k = x} := by
      rw [emb_iff_le_typeLT, typeLT_of_cofinal_aux hκ _ hx]
    refine h1.trans ?_
    have h2 : Emb {k | π k = x} (f '' {k | π k = x}) :=
      Emb.ofStrictMono (fun k => ⟨f k.1, k.1, k.2, rfl⟩) (fun a b hab => f.strictMono hab)
    refine h2.trans (emb_of_subset_block _ x ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact hk
  · left
    push Not at hc
    have hb : ∀ x, ∃ b, ∀ k, π k = x → k < b := by
      intro x
      have := hc x
      simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, fun k hk => hy k hk⟩
    choose b hbk using hb
    let R := Set.range π
    have hne : ∀ m : R, {k | π k = m.1}.Nonempty := by
      rintro ⟨m, k, rfl⟩
      exact ⟨k, rfl⟩
    let σ : R → κ.ord.ToType := fun m => wellFounded_lt.min _ (hne m)
    have hσ : StrictMono σ := by
      intro m m' hmm
      by_contra hle
      rw [not_lt] at hle
      have := hπ hle
      have e1 : π (σ m) = m.1 := wellFounded_lt.min_mem _ (hne m)
      have e2 : π (σ m') = m'.1 := wellFounded_lt.min_mem _ (hne m')
      rw [e1, e2] at this
      exact absurd hmm (not_lt.2 this)
    have : WellFoundedLT R :=
      Subrelation.wf (fun {a b} hab => hσ hab) (InvImage.wf σ wellFounded_lt)
    have hR : κ ≤ #R := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy⟩ := bounded_of_mk_lt hκ (Set.range fun m : R => b m.1)
        (mk_range_le.trans_lt hlt)
      have h1 := hbk (π y) y rfl
      have h2 := hy (b (π y)) ⟨⟨π y, y, rfl⟩, rfl⟩
      exact absurd (h1.trans h2) (lt_irrefl _)
    have h1 : Emb κ.ord.ToType R := by
      rw [emb_iff_le_typeLT]
      exact (Cardinal.ord_le_ord.2 hR).trans (ord_le_type _)
    exact h1.trans ⟨OrderEmbedding.subtype _⟩

/-- Laver 3.2(ii), reverse form. -/
noncomputable def sigmaLexDual {M : Type*} [LinearOrder M] (A : M → Type*)
    [∀ x, LinearOrder (A x)] : (Σₗ x : Mᵒᵈ, (A (OrderDual.ofDual x))ᵒᵈ) ≃o (Σₗ x, A x)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun z => OrderDual.toDual (toLex (⟨OrderDual.ofDual (ofLex z).1,
      OrderDual.ofDual (ofLex z).2⟩ : Σ x, A x)))
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ h)
    (by
      intro z
      exact ⟨toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual z)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual z)).2⟩, rfl⟩)

theorem emb_regular_sigma_dual (hκ : κ.IsRegular) {M : Type u} [LinearOrder M]
    {A : M → Type u} [∀ x, LinearOrder (A x)] (h : Emb (κ.ord.ToType)ᵒᵈ (Σₗ x, A x)) :
    Emb (κ.ord.ToType)ᵒᵈ M ∨ ∃ x, Emb (κ.ord.ToType)ᵒᵈ (A x) := by
  have h' : Emb κ.ord.ToType (Σₗ x : Mᵒᵈ, (A (OrderDual.ofDual x))ᵒᵈ) :=
    (emb_dual_left.1 h).trans (Emb.ofIso (sigmaLexDual A).symm)
  rcases emb_regular_sigma hκ h' with h1 | ⟨x, h1⟩
  · exact Or.inl (emb_dual_right.1 h1)
  · exact Or.inr ⟨OrderDual.ofDual x, emb_dual_right.1 h1⟩

end

/-! ## The classes `Cls α β` -/

/-- Laver's Cor. 3.4 class `{φ ∈ 𝔐 : α* ≰ φ, β ≰ φ}` (replaces `Q^{≤ η_{αβ}}`). -/
def Cls (α β : Cardinal.{u}) (L : Type u) [LinearOrder L] : Prop :=
  SigmaScattered L ∧ ¬ Emb (α.ord.ToType)ᵒᵈ L ∧ ¬ Emb β.ord.ToType L

section

variable {α β γ δ κ : Cardinal.{u}} {L L' : Type u} [LinearOrder L] [LinearOrder L']

theorem Cls.of_emb (h : Emb L L') (h' : Cls α β L') : Cls α β L :=
  ⟨h'.1.of_emb h, fun h₁ => h'.2.1 (h₁.trans h), fun h₂ => h'.2.2 (h₂.trans h)⟩

theorem Cls.of_iso (e : L ≃o L') : Cls α β L ↔ Cls α β L' :=
  ⟨fun h => h.of_emb (Emb.ofIso e.symm), fun h => h.of_emb (Emb.ofIso e)⟩

theorem Cls.mono (hα : α ≤ γ) (hβ : β ≤ δ) : Cls α β L → Cls γ δ L := by
  intro h
  refine ⟨h.1, fun e => h.2.1 ?_, fun e => h.2.2 ?_⟩
  · exact (emb_toType_iff.2 (Cardinal.ord_le_ord.2 hα)).dual.trans e
  · exact (emb_toType_iff.2 (Cardinal.ord_le_ord.2 hβ)).trans e

theorem Cls.dual : Cls α β L → Cls β α Lᵒᵈ := fun h =>
  ⟨h.1.dual, fun e => h.2.2 (emb_dual_iff.1 e), fun e => h.2.1 (emb_dual_right.1 e)⟩

theorem cls_of_finite (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) [Finite L] : Cls α β L :=
  ⟨sigmaScattered_of_countable, (not_emb_ord_of_mk_lt L ((lt_aleph0_of_finite L).trans_le hα)).2,
    (not_emb_ord_of_mk_lt L ((lt_aleph0_of_finite L).trans_le hβ)).1⟩

theorem cls_succ (L : Type u) [LinearOrder L] (h : SigmaScattered L) :
    let κ := Order.succ (max #L ℵ₀); κ.IsRegular ∧ ℵ₀ < κ ∧ Cls κ κ L := by
  intro κ
  have hL : #L < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  exact ⟨isRegular_succ (le_max_right _ _), (le_max_right _ _).trans_lt (Order.lt_succ _),
    h, (not_emb_ord_of_mk_lt L hL).2, (not_emb_ord_of_mk_lt L hL).1⟩

/-- Laver 3.2(i),(ii): `Cls α β` is closed under `Cls α β`-indexed sums (α, β regular). -/
theorem Cls.sigma (hα : α.IsRegular) (hβ : β.IsRegular) {M : Type u} [LinearOrder M]
    {A : M → Type u} [∀ x, LinearOrder (A x)] (hM : Cls α β M) (hA : ∀ x, Cls α β (A x)) :
    Cls α β (Σₗ x, A x) := by
  refine ⟨SigmaScattered.sigma hM.1 (fun x => (hA x).1), fun e => ?_, fun e => ?_⟩
  · rcases emb_regular_sigma_dual hα e with h | ⟨x, h⟩
    · exact hM.2.1 h
    · exact (hA x).2.1 h
  · rcases emb_regular_sigma hβ e with h | ⟨x, h⟩
    · exact hM.2.2 h
    · exact (hA x).2.2 h

/-! ### Added by review -/

/-- Used for universality in `Main/Decomp` (with `k = 2`). -/
theorem Cls.prodLex_fin (hα : α.IsRegular) (hβ : β.IsRegular) {M : Type u} [LinearOrder M]
    (hM : Cls α β M) (k : ℕ) : Cls α β (M ×ₗ ULift.{u} (Fin k)) := by
  let e : (Σₗ _ : M, ULift.{u} (Fin k)) ≃o (M ×ₗ ULift.{u} (Fin k)) :=
    StrictMono.orderIsoOfSurjective (fun z => toLex ((ofLex z).1, (ofLex z).2))
      (by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Prod.Lex.left _ _ h
        · exact Prod.Lex.right _ h)
      (fun z => ⟨toLex ⟨(ofLex z).1, (ofLex z).2⟩, rfl⟩)
  refine (Cls.of_iso e).1 (Cls.sigma hα hβ hM (fun _ => cls_of_finite hα.aleph0_le hβ.aleph0_le))

theorem mk_Iio_lt (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) : #(Set.Iio x) < κ :=
  mk_Iio_lt_aux x

theorem typeLT_of_cofinal (hκ : κ.IsRegular) (C : Set κ.ord.ToType) (hC : IsCofinal C) :
    typeLT C = κ.ord :=
  typeLT_of_cofinal_aux hκ C hC

theorem bounded_or_cofinal (hκ : κ.IsRegular) (C : Set κ.ord.ToType) :
    (∃ y, ∀ x ∈ C, x < y) ∨ typeLT C = κ.ord := by
  by_cases hC : IsCofinal C
  · exact Or.inr (typeLT_of_cofinal hκ C hC)
  · left
    simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hC
    obtain ⟨y, hy⟩ := hC
    exact ⟨y, hy⟩

theorem not_emb_iff_typeLT_lt (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}} :
    ¬ Emb o.ToType W ↔ typeLT W < o := by
  rw [emb_iff_le_typeLT, not_le]

end

end Laver
