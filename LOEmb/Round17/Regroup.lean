import LOEmb.Round16.LavDec

/-!
# Round 17: regrouping (`lem:prelim:regroup`)

* `StrongRSum A` : `Σₗ a : κ.ord.ToType, A a` is an `R_κ`-sum in strong form
  (`def:prelim:sums`): all blocks nonempty and `S_a = Σ_{c ≤ a} A_c ↪ A_{a+1}`.
* `regroup_of_seq` : the first (Laver-free) part of the proof of `lem:prelim:regroup`.
-/

universe u

namespace LOEmb.Round17

open LOEmb Laver Cardinal Ordinal Order LOEmb.Round16

section Strong

variable {κ : Cardinal.{u}}

/-- `def:prelim:sums`, strong form: every block is nonempty and, whenever `b` is the successor of
`a`, the partial sum `S_a = Σ_{c ≤ a} A c` embeds in `A b`. -/
def StrongRSum (A : κ.ord.ToType → Type u) [∀ a, LinearOrder (A a)] : Prop :=
  (∀ a, Nonempty (A a)) ∧ ∀ a b : κ.ord.ToType, a ⋖ b → Emb (Σₗ c : Set.Iic a, A c) (A b)

/-- Mirror: `Σₗ a : (κ.ord.ToType)ᵒᵈ, E a` (`… + E₂ + E₁ + E₀`) is an `L_κ`-sum in strong form:
blocks nonempty and the final segment `F_a = E_a + ⋯ + E_0` embeds in `E_{a+1}`. -/
def StrongLSum (E : (κ.ord.ToType)ᵒᵈ → Type u) [∀ a, LinearOrder (E a)] : Prop :=
  (∀ a, Nonempty (E a)) ∧ ∀ a b : κ.ord.ToType, a ⋖ b →
    Emb (Σₗ c : Set.Ici (OrderDual.toDual a), E c) (E (OrderDual.toDual b))

end Strong

section Seq

variable {X : Type u} [LinearOrder X] {κ : Cardinal.{u}}

private theorem mk_Iio_lt' (x : κ.ord.ToType) : #(Set.Iio x) < κ := by
  have := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at this

/-- The successor step of the proof: for every index `c` there is `c' > c` with
`X_{≤ p c} ↪ (p c, p c']`. -/
theorem exists_next (hX : RightIndec X) (hκ : κ.IsRegular) (p : κ.ord.ToType → X)
    (hp : StrictMono p) (hcof : ∀ x, ∃ ξ, x ≤ p ξ) (c : κ.ord.ToType) :
    ∃ c', c < c' ∧ Emb (Set.Iic (p c)) (Set.Ioc (p c) (p c')) := by
  obtain ⟨c₁, hc₁⟩ := exists_gt_toType hκ c
  have hne : (Set.Ioi (p c)).Nonempty := ⟨p c₁, hp hc₁⟩
  obtain ⟨g⟩ := hX (Set.Ioi (p c)) (IsUpperSet.Ioi _) hne
  obtain ⟨ξ, hξ⟩ := hcof (g (p c)).1
  refine ⟨max ξ c₁, lt_of_lt_of_le hc₁ (le_max_right _ _), ?_⟩
  refine Emb.ofStrictMono (fun y => (⟨(g y.1).1, (g y.1).2, ?_⟩ : Set.Ioc (p c) (p (max ξ c₁))))
    (fun a b h => g.strictMono h)
  exact (show (g y.1).1 ≤ (g (p c)).1 from g.monotone y.2).trans (hξ.trans (hp.monotone (le_max_left _ _)))

/-- The index recursion of the proof of `lem:prelim:regroup`: given any `next : K → K`, there is
`e : K → K` with `a ≤ e a` and `next (e b) ≤ e a` for all `b < a`. -/
theorem exists_index_seq (hκ : κ.IsRegular) (next : κ.ord.ToType → κ.ord.ToType) :
    ∃ e : κ.ord.ToType → κ.ord.ToType, ∀ a, a ≤ e a ∧ ∀ b, b < a → next (e b) ≤ e a := by
  classical
  let F : ∀ a : κ.ord.ToType, (∀ b, b < a → κ.ord.ToType) → κ.ord.ToType := fun a rec =>
    max a (Classical.choose (bounded_of_mk_lt hκ
      (Set.range (fun b : Set.Iio a => next (rec b.1 b.2)))
      ((Cardinal.mk_range_le).trans_lt (mk_Iio_lt' a))))
  let e : κ.ord.ToType → κ.ord.ToType := wellFounded_lt.fix F
  refine ⟨e, fun a => ?_⟩
  have he : e a = F a (fun b _ => e b) := wellFounded_lt.fix_eq F a
  refine ⟨he ▸ le_max_left _ _, fun b hb => ?_⟩
  rw [he]
  refine le_trans (le_of_lt ?_) (le_max_right _ _)
  exact Classical.choose_spec (bounded_of_mk_lt hκ
      (Set.range (fun b : Set.Iio a => next (e b.1)))
      ((Cardinal.mk_range_le).trans_lt (mk_Iio_lt' a))) _ ⟨⟨b, hb⟩, rfl⟩

/-- **`lem:prelim:regroup`, first part (ZFC, no Laver).** Let `κ` be regular and `X` a
right-indecomposable order with a strictly increasing cofinal sequence `p : κ → X`. Then `X` is
*isomorphic* to an `R_κ`-sum `Σₗ a < κ, A a` in strong form. -/
theorem regroup_of_seq (hX : RightIndec X) (hκ : κ.IsRegular) (p : κ.ord.ToType → X)
    (hp : StrictMono p) (hcof : ∀ x, ∃ ξ, x ≤ p ξ) :
    ∃ (A : κ.ord.ToType → Type u) (_ : ∀ a, LinearOrder (A a)),
      Nonempty (X ≃o Σₗ a, A a) ∧ StrongRSum A := by
  classical
  choose next hnext hemb using exists_next hX hκ p hp hcof
  obtain ⟨e, he⟩ := exists_index_seq hκ next
  have hemono : StrictMono e := fun b a hba =>
    (hnext (e b)).trans_le ((he a).2 b hba)
  have hex : ∀ x : X, ∃ a, x ≤ p (e a) := by
    intro x
    obtain ⟨ξ, hξ⟩ := hcof x
    exact ⟨ξ, hξ.trans (hp.monotone (he ξ).1)⟩
  let π : X → κ.ord.ToType := fun x => wellFounded_lt.min {a | x ≤ p (e a)} (hex x)
  have hπmem : ∀ x, x ≤ p (e (π x)) := fun x => wellFounded_lt.min_mem {a | x ≤ p (e a)} (hex x)
  have hπle : ∀ x a, π x ≤ a ↔ x ≤ p (e a) := by
    intro x a
    constructor
    · intro h; exact (hπmem x).trans (hp.monotone (hemono.monotone h))
    · intro h; exact WellFoundedLT.min_le h
  have hπmono : Monotone π := fun x y hxy => (hπle x (π y)).2 (hxy.trans (hπmem y))
  refine ⟨fun a => {x // π x = a}, fun a => inferInstance,
    ⟨(isoSigmaFiber π hπmono).symm⟩, fun a => ⟨⟨p (e a), ?_⟩⟩, fun a b hab => ?_⟩
  · refine le_antisymm ((hπle _ _).2 le_rfl) ?_
    by_contra h
    rw [not_le] at h
    have := (hπle (p (e a)) (π (p (e a)))).1 le_rfl
    exact absurd (hp.le_iff_le.1 this) (not_le.2 (hemono h))
  · -- `S_a ↪ X_{≤ p (e a)} ↪ (p (e a), p (next (e a))] ↪ A b`.
    have h1 : Emb (Σₗ c : Set.Iic a, {x // π x = c.1}) (Set.Iic (p (e a))) := by
      refine Emb.ofStrictMono (fun z => (⟨(ofLex z).2.1, ?_⟩ : Set.Iic (p (e a)))) ?_
      · have : π (ofLex z).2.1 ≤ a := (ofLex z).2.2.trans_le (ofLex z).1.2
        exact (hπle _ _).1 this
      · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
        rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · show x < y
          by_contra hyx
          rw [not_lt] at hyx
          have := hπmono hyx
          rw [hx, hy] at this
          exact absurd h (not_lt.2 this)
        · exact h
    have h3 : Emb (Set.Ioc (p (e a)) (p (next (e a)))) {x // π x = b} := by
      refine Emb.ofStrictMono (fun y => (⟨y.1, ?_⟩ : {x // π x = b})) (fun _ _ h => h)
      have hle : π y.1 ≤ b := (hπle _ _).2 (y.2.2.trans (hp.monotone ((he b).2 a hab.lt)))
      have hgt : a < π y.1 := by
        by_contra h
        rw [not_lt] at h
        exact absurd ((hπle _ _).1 h) (not_le.2 y.2.1)
      exact le_antisymm hle (hab.ge_of_gt hgt)
    exact h1.trans ((hemb (e a)).trans h3)

/-- Every nonempty order without greatest element has a strictly increasing cofinal sequence
indexed by a regular cardinal (`rem:prelim:cf`). -/
theorem exists_regular_cofinal_seq [Nonempty X] [NoMaxOrder X] :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∃ p : κ.ord.ToType → X, StrictMono p ∧ ∀ x, ∃ ξ, x ≤ p ξ := by
  obtain ⟨C, hC, hwf⟩ := exists_wellOrdered_cofinal X
  have := hwf
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨c₀, hc₀, -⟩ := hC x₀
  have : Nonempty C := ⟨⟨c₀, hc₀⟩⟩
  have : NoMaxOrder C := ⟨fun c => by
    obtain ⟨x, hx⟩ := exists_gt c.1
    obtain ⟨c', hc', hxc'⟩ := hC x
    exact ⟨⟨c', hc'⟩, show c.1 < c' from hx.trans_le hxc'⟩⟩
  obtain ⟨s, hs, hst⟩ := Ordinal.exists_ord_cof_eq C
  refine ⟨Order.cof C, ⟨Order.aleph0_le_cof, (Order.cof_ord_cof C).ge⟩, ?_⟩
  obtain ⟨e⟩ := wellOrder_iso_toType s
  rw [hst] at e
  refine ⟨fun ξ => (e.symm ξ).1.1, fun a b h => e.symm.strictMono h, fun x => ?_⟩
  obtain ⟨c, hc, hxc⟩ := hC x
  obtain ⟨t, ht, hct⟩ := hs ⟨c, hc⟩
  refine ⟨e ⟨t, ht⟩, ?_⟩
  simp only [OrderIso.symm_apply_apply]
  exact hxc.trans hct

end Seq

/-! ## Reversal of indexed sums -/

section Dual

variable {I : Type u} [LinearOrder I]

/-- `(Σₗ i, A i)* ≅ Σₗ i ∈ I*, (A i)*`. -/
noncomputable def sigmaDualIso (A : I → Type u) [∀ i, LinearOrder (A i)] :
    (Σₗ i, A i)ᵒᵈ ≃o Σₗ i : Iᵒᵈ, (A (OrderDual.ofDual i))ᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun z => toLex (⟨OrderDual.toDual (ofLex (OrderDual.ofDual z)).1,
      OrderDual.toDual (ofLex (OrderDual.ofDual z)).2⟩ : Σ i : Iᵒᵈ, (A (OrderDual.ofDual i))ᵒᵈ))
    (by
      have key : ∀ x y : Σₗ i, A i, y < x →
          (toLex (⟨OrderDual.toDual (ofLex x).1, OrderDual.toDual (ofLex x).2⟩ :
            Σ i : Iᵒᵈ, (A (OrderDual.ofDual i))ᵒᵈ)) <
          toLex (⟨OrderDual.toDual (ofLex y).1, OrderDual.toDual (ofLex y).2⟩ :
            Σ i : Iᵒᵈ, (A (OrderDual.ofDual i))ᵒᵈ) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Sigma.Lex.left _ _ h
        · exact Sigma.Lex.right _ _ h
      intro z w h
      exact key (OrderDual.ofDual z) (OrderDual.ofDual w) h)
    (by
      rintro ⟨i, a⟩
      exact ⟨OrderDual.toDual (toLex (⟨OrderDual.ofDual i, OrderDual.ofDual a⟩ : Σ i, A i)), rfl⟩)

end Dual

/-! ## The mirror (`L_κ`-sums) -/

section Mirror

variable {X : Type u} [LinearOrder X] {κ : Cardinal.{u}}

/-- **`lem:prelim:regroup`, first part, mirror.** A left-indecomposable `X` with a strictly
decreasing coinitial sequence `q : κ → X` (`κ` regular) is isomorphic to an `L_κ`-sum in strong
form. -/
theorem regroup_of_seq_left (hX : LeftIndec X) (hκ : κ.IsRegular) (q : κ.ord.ToType → X)
    (hq : StrictAnti q) (hcoi : ∀ x, ∃ ξ, q ξ ≤ x) :
    ∃ (E : (κ.ord.ToType)ᵒᵈ → Type u) (_ : ∀ a, LinearOrder (E a)),
      Nonempty (X ≃o Σₗ a, E a) ∧ StrongLSum E := by
  obtain ⟨A, inst, ⟨φ⟩, hne, hstr⟩ := regroup_of_seq (X := Xᵒᵈ) (rightIndec_dual_iff.2 hX) hκ
    (fun ξ => OrderDual.toDual (q ξ)) (fun a b h => hq h) (fun x => hcoi (OrderDual.ofDual x))
  refine ⟨fun a => (A (OrderDual.ofDual a))ᵒᵈ, fun a => inferInstance,
    ⟨(OrderIso.dualDual X).trans (φ.dual.trans (sigmaDualIso A))⟩,
    fun a => ⟨OrderDual.toDual (hne _).some⟩, fun a b hab => ?_⟩
  have h1 := (hstr a b hab).dual
  have h2 : Emb (Σₗ c : Set.Ici (OrderDual.toDual a), (A (OrderDual.ofDual c.1))ᵒᵈ)
      (Σₗ c : (Set.Iic a)ᵒᵈ, (A (OrderDual.ofDual c).1)ᵒᵈ) := by
    refine Emb.sigma_map (B := fun c : (Set.Iic a)ᵒᵈ => (A (OrderDual.ofDual c).1)ᵒᵈ)
      (OrderEmbedding.ofStrictMono
        (fun c => OrderDual.toDual (⟨OrderDual.ofDual c.1, c.2⟩ : Set.Iic a)) ?_) ?_
    · intro c d h; exact h
    · intro c; exact Emb.refl _
  exact h2.trans ((Emb.ofIso (sigmaDualIso (fun c : Set.Iic a => A c.1)).symm).trans h1)

end Mirror

/-! ## Blocks as finite sums of indecomposables (uses `lav_dec`) -/

section Blocks

/-- Every scattered block is `≡` a finite sum of nonempty indecomposable orders
(Round 16 `lav_dec`, i.e. `thm:prelim:laver-dec`(a)), chosen uniformly in the index. -/
theorem blocks_finite_sums {I : Type u} (A : I → Type u) [∀ i, LinearOrder (A i)]
    (hs : ∀ i, Scattered (A i)) :
    ∃ (n : I → ℕ) (Y : ∀ i, Fin (n i) → Type u) (_ : ∀ i j, LinearOrder (Y i j)),
      (∀ i, Equi (A i) (Σₗ j, Y i j)) ∧ ∀ i j, Nonempty (Y i j) ∧ CutIndec (Y i j) := by
  choose n Y inst h using fun i => lav_dec (A i) (Laver.Scattered.sigmaScattered (hs i))
  exact ⟨n, Y, inst, fun i => (h i).1, fun i j => ⟨((h i).2 j).1, ((h i).2 j).2.1⟩⟩

variable {κ : Cardinal.{u}}

/-- `X` is `≡` an `R_κ`-sum in strong form whose blocks are (literally) finite sums of nonempty
indecomposable orders. -/
def RRegroup (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] : Prop :=
  ∃ (n : κ.ord.ToType → ℕ) (Y : ∀ a, Fin (n a) → Type u) (_ : ∀ a j, LinearOrder (Y a j)),
    Equi X (Σₗ a, Σₗ j, Y a j) ∧ StrongRSum (fun a => Σₗ j, Y a j) ∧
      ∀ a j, Nonempty (Y a j) ∧ CutIndec (Y a j)

/-- Mirror of `RRegroup`: `≡` an `L_κ`-sum in strong form with finite-sum blocks. -/
def LRegroup (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] : Prop :=
  ∃ (n : (κ.ord.ToType)ᵒᵈ → ℕ) (Y : ∀ a, Fin (n a) → Type u) (_ : ∀ a j, LinearOrder (Y a j)),
    Equi X (Σₗ a, Σₗ j, Y a j) ∧ StrongLSum (fun a => Σₗ j, Y a j) ∧
      ∀ a j, Nonempty (Y a j) ∧ CutIndec (Y a j)

variable {X : Type u} [LinearOrder X]

/-- **`lem:prelim:regroup`** (given the cofinal sequence). -/
theorem rRegroup_of_seq (hX : RightIndec X) (hs : Scattered X) (hκ : κ.IsRegular)
    (p : κ.ord.ToType → X) (hp : StrictMono p) (hcof : ∀ x, ∃ ξ, x ≤ p ξ) : RRegroup κ X := by
  obtain ⟨A, inst, ⟨φ⟩, hne, hstr⟩ := regroup_of_seq hX hκ p hp hcof
  have hAs : ∀ a, Scattered (A a) := fun a =>
    hs.of_emb ((emb_block (A := A) a).trans (Emb.ofIso φ.symm))
  obtain ⟨n, Y, instY, hY, hYi⟩ := blocks_finite_sums A hAs
  refine ⟨n, Y, instY, ?_, ⟨fun a => ?_, fun a b hab => ?_⟩, hYi⟩
  · exact (Equi.ofIso φ).trans ⟨Emb.sigma fun a => (hY a).1, Emb.sigma fun a => (hY a).2⟩
  · have := hne a
    exact (hY a).1.nonempty
  · exact ((Emb.sigma fun c : Set.Iic a => (hY c.1).2).trans (hstr a b hab)).trans (hY b).1

/-- **`lem:prelim:regroup`, mirror** (given the coinitial sequence). -/
theorem lRegroup_of_seq (hX : LeftIndec X) (hs : Scattered X) (hκ : κ.IsRegular)
    (q : κ.ord.ToType → X) (hq : StrictAnti q) (hcoi : ∀ x, ∃ ξ, q ξ ≤ x) : LRegroup κ X := by
  obtain ⟨E, inst, ⟨φ⟩, hne, hstr⟩ := regroup_of_seq_left hX hκ q hq hcoi
  have hEs : ∀ a, Scattered (E a) := fun a =>
    hs.of_emb ((emb_block (A := E) a).trans (Emb.ofIso φ.symm))
  obtain ⟨n, Y, instY, hY, hYi⟩ := blocks_finite_sums E hEs
  refine ⟨n, Y, instY, ?_, ⟨fun a => ?_, fun a b hab => ?_⟩, hYi⟩
  · exact (Equi.ofIso φ).trans ⟨Emb.sigma fun a => (hY a).1, Emb.sigma fun a => (hY a).2⟩
  · have := hne a
    exact (hY a).1.nonempty
  · exact ((Emb.sigma fun c : Set.Ici (OrderDual.toDual a) => (hY c.1).2).trans
      (hstr a b hab)).trans (hY _).1

/-- An infinite right-indecomposable order has no greatest element. -/
theorem noMaxOrder_of_rightIndec [Infinite X] (hX : RightIndec X) : NoMaxOrder X := by
  refine ⟨fun a => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨f⟩ := hX (Set.Ici a) (IsUpperSet.Ici a) ⟨a, le_rfl⟩
  have hsub : Subsingleton X := ⟨fun x y => f.injective (Subtype.ext
    (le_antisymm (h _ |>.trans (f y).2) (h _ |>.trans (f x).2)))⟩
  exact not_finite X

/-- An infinite left-indecomposable order has no least element. -/
theorem noMinOrder_of_leftIndec [Infinite X] (hX : LeftIndec X) : NoMinOrder X := by
  have : Infinite Xᵒᵈ := ‹Infinite X›
  have := noMaxOrder_of_rightIndec (X := Xᵒᵈ) (rightIndec_dual_iff.2 hX)
  exact ⟨fun a => let ⟨b, hb⟩ := exists_gt (OrderDual.toDual a); ⟨OrderDual.ofDual b, hb⟩⟩

/-- **`lem:prelim:regroup`** (relative to `lav_dec`, kernel-checked in Round 16). Every infinite
scattered right-indecomposable order is `≡` an `R_κ`-sum in strong form whose blocks are finite
sums of indecomposable orders, for a regular `κ` (namely the length of a cofinal well-ordered
sequence, `κ = cf X`). -/
theorem regroup_right [Infinite X] (hX : RightIndec X) (hs : Scattered X) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ RRegroup κ X := by
  have := noMaxOrder_of_rightIndec hX
  obtain ⟨κ, hκ, p, hp, hcof⟩ := exists_regular_cofinal_seq (X := X)
  exact ⟨κ, hκ, rRegroup_of_seq hX hs hκ p hp hcof⟩

/-- **`lem:prelim:regroup`**, mirror. -/
theorem regroup_left [Infinite X] (hX : LeftIndec X) (hs : Scattered X) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ LRegroup κ X := by
  have := noMinOrder_of_leftIndec hX
  have : Nonempty X := inferInstance
  have : Nonempty Xᵒᵈ := ‹Nonempty X›
  obtain ⟨κ, hκ, p, hp, hcof⟩ := exists_regular_cofinal_seq (X := Xᵒᵈ)
  exact ⟨κ, hκ, lRegroup_of_seq hX hs hκ (fun ξ => OrderDual.ofDual (p ξ))
    (fun a b h => hp h) (fun x => hcof (OrderDual.toDual x))⟩

/-- **`lem:prelim:regroup`, last sentence** (uses `lav_dec_b`): every infinite scattered
indecomposable order is `≡` an `R_κ`-sum or an `L_κ`-sum in strong form (blocks finite sums of
indecomposables), for some infinite regular `κ`. -/
theorem regroup_indec [Infinite X] (hs : Scattered X) (hX : CutIndec X) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ (RRegroup κ X ∨ LRegroup κ X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  rcases lav_dec_b X hs hX ⟨a, b, hab⟩ with h | h
  · obtain ⟨κ, hκ, h'⟩ := regroup_right h hs
    exact ⟨κ, hκ, Or.inl h'⟩
  · obtain ⟨κ, hκ, h'⟩ := regroup_left h hs
    exact ⟨κ, hκ, Or.inr h'⟩

end Blocks

end LOEmb.Round17
