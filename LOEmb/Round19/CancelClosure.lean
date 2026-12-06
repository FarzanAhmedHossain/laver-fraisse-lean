import LOEmb.Round18.Word

/-!
# Round 19: closure properties of `𝔉` (report, Proposition 25.23 (a), (b))

`𝔉` is `HasCIWord` (orders `≡` a finite sum of CI orders, Round 18).

* `hasCIWord_of_partition`: an order cut into finitely many convex pieces, each in `𝔉`, is in
  `𝔉` (finite sums of members of `𝔉`).
* `hasCIWord_sum`, `hasCIWord_dual`, `inF_padd`, `inF_rev`: closure under `+` and reversal.
* `cutIndec_lexProd` (**25.23 (a)**): if `L` is CI with `|L| ≥ 2`, then `u · L = L ×ₗ U` is CI
  for **every** `U` (nonemptiness of `U` is not needed).
* `hasCIWord_lexProd` (**25.23 (b)**, products): `u, L ∈ 𝔉 ⇒ u · L ∈ 𝔉`.
-/

set_option linter.style.numericProjections false

universe u v

namespace LOEmb.Round19

open LOEmb LOEmb.Round16 LOEmb.Round18 Sum OrderDual

/-! ### Finite partitions -/

/-- An order is `≡` the indexed sum of the fibres of a monotone map. -/
theorem equi_sigma_fibres {Y : Type u} [LinearOrder Y] {J : Type} [LinearOrder J]
    (s : Y → J) (hs : Monotone s) : Equi Y (Σₗ j, (s ⁻¹' {j})) := by
  refine ⟨emb_of_fibres s (fun z => (ofLex z).1) (sigmaWord_mono _) hs (fun j =>
      Emb.ofStrictMono (fun w => ⟨toLex ⟨j, w⟩, rfl⟩) (fun _ _ h => Sigma.Lex.right _ _ h)), ?_⟩
  refine Emb.ofStrictMono (fun z => ((ofLex z).2 : Y)) ?_
  rintro ⟨i, a⟩ ⟨i', b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · by_contra hc
    have := hs (not_lt.1 hc)
    change s b.1 ≤ s a.1 at this
    rw [show s a.1 = i from a.2, show s b.1 = i' from b.2] at this
    exact absurd h (not_lt.2 this)
  · exact h

/-- **Finite sums in `𝔉`.** If `s : Y → J` is monotone, `J` finite, and every fibre is in `𝔉`,
then `Y ∈ 𝔉`. -/
theorem hasCIWord_of_partition {Y : Type u} [LinearOrder Y] {J : Type} [LinearOrder J]
    [Finite J] (s : Y → J) (hs : Monotone s) (h : ∀ j, HasCIWord (s ⁻¹' {j})) :
    HasCIWord Y := by
  choose Y' inst I instI fin p hp hci e using h
  have : Finite (Σₗ j, I j) := inferInstanceAs (Finite (Σ j, I j))
  let P : (Σₗ j, Y' j) → (Σₗ j, I j) := fun z => toLex ⟨(ofLex z).1, p _ (ofLex z).2⟩
  have hP : Monotone P := by
    rintro ⟨j, a⟩ ⟨j', b⟩ hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [heq]
    · rcases hlt with ⟨a1, b1, h⟩ | ⟨a1, b1, h⟩
      · exact le_of_lt (Sigma.Lex.left _ _ h)
      · rcases eq_or_lt_of_le (hp _ h.le) with h' | h'
        · apply le_of_eq
          simp only [P]
          exact congrArg (fun t => toLex (⟨_, t⟩ : Σ j, I j)) h'
        · exact le_of_lt (Sigma.Lex.right _ _ h')
  refine ⟨Σₗ j, Y' j, inferInstance, Σₗ j, I j, inferInstance, this, P, hP, ?_, ?_⟩
  · rintro ⟨j, i⟩
    refine (hci j i).of_equi ⟨Emb.ofStrictMono (fun y => ⟨toLex ⟨j, y.1⟩, ?_⟩) ?_, ?_⟩
    · show toLex (⟨j, p j y.1⟩ : Σ j, I j) = toLex ⟨j, i⟩
      rw [show p j y.1 = i from y.2]
    · intro a b h
      exact Sigma.Lex.right _ _ h
    · refine emb_of_lift (fun z => z.1) (fun _ _ h => h)
        (fun y : (p j ⁻¹' {i}) => (toLex (⟨j, y.1⟩ : Σ j, Y' j)))
        (fun _ _ h => Sigma.Lex.right _ _ h) (fun z => ?_)
      obtain ⟨⟨j', y⟩, hz⟩ := z
      have hz' : (⟨j', p j' y⟩ : Σ j, I j) = ⟨j, i⟩ := toLex.injective hz
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hz'
      exact ⟨⟨y, eq_of_heq h2⟩, rfl⟩
  · exact Equi.trans (⟨Emb.sigma (fun j => (e j).1), Emb.sigma (fun j => (e j).2)⟩ :
      Equi (Σₗ j, Y' j) (Σₗ j, (s ⁻¹' {j}))) (equi_sigma_fibres s hs).symm

/-! ### Sums and reversal -/

/-- `𝔉` is closed under binary sums (25.23 (b)). -/
theorem hasCIWord_sum {A B : Type u} [LinearOrder A] [LinearOrder B] (hA : HasCIWord A)
    (hB : HasCIWord B) : HasCIWord (A ⊕ₗ B) := by
  let s : A ⊕ₗ B → Bool := fun z => (ofLex z).isRight
  have hs : Monotone s := by
    intro z z' h
    induction z using lexSum_ind with
    | hl a => exact Bool.false_le _
    | hr b =>
      induction z' using lexSum_ind with
      | hl a' => exact absurd h Sum.Lex.not_inr_le_inl
      | hr b' => exact le_rfl
  refine hasCIWord_of_partition s hs (fun j => ?_)
  cases j
  · refine hA.of_equi ⟨Emb.ofStrictMono (fun a => ⟨toLex (inl a), rfl⟩)
      (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h), ?_⟩
    refine emb_of_lift (fun z => z.1) (fun _ _ h => h) (fun a : A => (toLex (inl a) : A ⊕ₗ B))
      (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h) (fun z => ?_)
    obtain ⟨z, hz⟩ := z
    induction z using lexSum_ind with
    | hl a => exact ⟨a, rfl⟩
    | hr b => exact absurd hz (by simp [s])
  · refine hB.of_equi ⟨Emb.ofStrictMono (fun b => ⟨toLex (inr b), rfl⟩)
      (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h), ?_⟩
    refine emb_of_lift (fun z => z.1) (fun _ _ h => h) (fun b : B => (toLex (inr b) : A ⊕ₗ B))
      (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h) (fun z => ?_)
    obtain ⟨z, hz⟩ := z
    induction z using lexSum_ind with
    | hl a => exact absurd hz (by simp [s])
    | hr b => exact ⟨b, rfl⟩

/-- CI is invariant under reversal. -/
theorem cutIndec_dual {X : Type u} [LinearOrder X] (h : CutIndec X) : CutIndec Xᵒᵈ := by
  intro D hD
  let D' : Set X := {x | toDual x ∉ D}
  have hD' : IsLowerSet D' := fun a b hba ha hb => ha (hD (OrderDual.toDual_le_toDual.2 hba) hb)
  rcases h D' hD' with h' | h'
  · refine Or.inr (h'.dual.trans (Emb.ofStrictMono
      (fun z => (⟨toDual (ofDual z).1, (ofDual z).2⟩ : (Dᶜ : Set Xᵒᵈ))) (fun _ _ h => h)))
  · refine Or.inl (h'.dual.trans (Emb.ofStrictMono
      (fun z => (⟨toDual (ofDual z).1, not_not.1 (ofDual z).2⟩ : D)) (fun _ _ h => h)))

/-- `𝔉` is closed under reversal (25.23 (b)). -/
theorem hasCIWord_dual {A : Type u} [LinearOrder A] (hA : HasCIWord A) : HasCIWord Aᵒᵈ := by
  obtain ⟨Y', _, I, _, _, p, hp, hci, e⟩ := hA
  refine ⟨Y'ᵒᵈ, inferInstance, Iᵒᵈ, inferInstance, inferInstanceAs (Finite I),
    fun y => toDual (p (ofDual y)), fun a b h => hp h, fun i => ?_, e.dual⟩
  refine (cutIndec_dual (hci (ofDual i))).of_equi ⟨Emb.ofStrictMono
    (fun z => ⟨toDual (ofDual z).1, (ofDual z).2⟩) (fun _ _ h => h), Emb.ofStrictMono
    (fun z => toDual (⟨ofDual z.1, z.2⟩ : p ⁻¹' {ofDual i})) (fun _ _ h => h)⟩

/-! ### Products `u · L = L ×ₗ U` -/

section Prod

variable {L : Type u} {L' : Type v} {U : Type u} [LinearOrder L] [LinearOrder L']
  [LinearOrder U]

/-- Replacing the outer factor along an embedding. -/
theorem lexProd_map_strictMono (e : L ↪o L') :
    StrictMono (fun z : L ×ₗ U => toLex (e (ofLex z).1, (ofLex z).2)) := by
  intro z z' h
  rcases Prod.Lex.lt_iff.1 h with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (e.strictMono h1))
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by simp [h1], h2⟩)

theorem emb_lexProd_left (h : Emb L L') : Emb (L ×ₗ U) (L' ×ₗ U) :=
  let ⟨e⟩ := h
  Emb.ofStrictMono _ (lexProd_map_strictMono e)

/-- Lifting an embedding `L ↪ S` with `S × U ⊆ T` to `L ×ₗ U ↪ T`. -/
theorem emb_lexProd_into {S : Set L} {T : Set (L ×ₗ U)} (hST : ∀ l ∈ S, ∀ x, toLex (l, x) ∈ T)
    (h : Emb L S) : Emb (L ×ₗ U) T := by
  obtain ⟨e⟩ := h
  refine Emb.ofStrictMono (fun z => ⟨toLex ((e (ofLex z).1).1, (ofLex z).2),
    hST _ (e (ofLex z).1).2 _⟩) ?_
  intro z z' h
  show toLex ((e (ofLex z).1).1, (ofLex z).2) < toLex ((e (ofLex z').1).1, (ofLex z').2)
  rcases Prod.Lex.lt_iff.1 h with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (e.strictMono h1))
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by simp [h1], h2⟩)

/-- **Proposition 25.23 (a)** (ZFC). If `L` is CI with at least two points, then
`u · L = L ×ₗ U` is CI, for every `U`. -/
theorem cutIndec_lexProd (hL : CutIndec L) (h2 : ∃ a b : L, a ≠ b) : CutIndec (L ×ₗ U) := by
  classical
  intro D hD
  let DL : Set L := {l | ∀ x : U, toLex (l, x) ∈ D}
  let EL : Set L := {l | ∃ x : U, toLex (l, x) ∈ D}
  have hlex : ∀ {a b : L}, a < b → ∀ x y : U, toLex (a, x) ≤ toLex (b, y) := fun h x y =>
    (Prod.Lex.toLex_lt_toLex.2 (Or.inl h)).le
  have hDL : IsLowerSet DL := by
    intro a b hba ha x
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact ha x
    · exact hD (hlex hlt x x) (ha x)
  -- at most one block is split
  have split : ∀ l m : L, l ∈ EL → l ∉ DL → m ∈ EL → m ∉ DL → l = m := by
    have key : ∀ l m : L, l < m → m ∈ EL → l ∉ DL → False := by
      intro l m hlm ⟨x, hx⟩ hl
      apply hl
      intro x'
      exact hD (hlex hlm x' x) hx
    intro l m hl hl' hm hm'
    rcases lt_trichotomy l m with h | h | h
    · exact (key l m h hm hl').elim
    · exact h
    · exact (key m l h hl hm').elim
  by_cases h1 : Emb L DL
  · exact Or.inl (emb_lexProd_into (S := DL) (T := D) (fun l hl x => hl x) h1)
  by_cases h3 : Emb L (ELᶜ : Set L)
  · exact Or.inr (emb_lexProd_into (S := ELᶜ) (T := Dᶜ) (fun l hl x hx => hl ⟨x, hx⟩) h3)
  exfalso
  have hEL : IsLowerSet EL := by
    intro a b hba ⟨x, hx⟩
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact ⟨x, hx⟩
    · exact ⟨x, hD (hlex hlt x x) hx⟩
  rcases hL EL hEL with h4 | h4
  · obtain ⟨g⟩ := h4
    let D' : Set L := {l | (g l : L) ∈ DL}
    have hD' : IsLowerSet D' := fun a b hba ha => hDL (g.monotone hba) ha
    rcases hL D' hD' with h5 | h5
    · exact h1 (h5.trans (Emb.ofStrictMono (fun l => ⟨g l.1, l.2⟩)
        (fun _ _ h => g.strictMono h)))
    · obtain ⟨a, b, hab⟩ := h2
      obtain ⟨k⟩ := h5
      apply hab
      apply k.injective
      apply Subtype.ext
      apply g.injective
      exact Subtype.ext (split _ _ (g (k a)).2 (k a).2 (g (k b)).2 (k b).2)
  · exact h3 h4

/-- An order with exactly one point times `U` is `≡ U`. -/
theorem equi_lexProd_unique {P : Type u} [LinearOrder P] (p₀ : P) (hP : ∀ p : P, p = p₀) :
    Equi (P ×ₗ U) U := by
  refine ⟨Emb.ofStrictMono (fun z => (ofLex z).2) (fun z z' h => ?_),
    Emb.ofStrictMono (fun x => toLex (p₀, x)) (fun x x' h => Prod.Lex.toLex_lt_toLex.2
      (Or.inr ⟨rfl, h⟩))⟩
  rcases Prod.Lex.lt_iff.1 h with h1 | ⟨-, h2⟩
  · rw [hP (ofLex z).1, hP (ofLex z').1] at h1
    exact absurd h1 (lt_irrefl _)
  · exact h2

theorem cutIndec_of_isEmpty {X : Type u} [LinearOrder X] [IsEmpty X] : CutIndec X :=
  fun _ _ => Or.inl (Emb.ofStrictMono (fun z => isEmptyElim z) (fun z => isEmptyElim z))

end Prod

/-- **Proposition 25.23 (b)**, products (ZFC). If `u, L ∈ 𝔉` then `u · L = L ×ₗ U ∈ 𝔉`. -/
theorem hasCIWord_lexProd {L U : Type u} [LinearOrder L] [LinearOrder U] (hL : HasCIWord L)
    (hU : HasCIWord U) : HasCIWord (L ×ₗ U) := by
  classical
  obtain ⟨L', _, I, _, _, p, hp, hci, e⟩ := hL
  refine HasCIWord.of_equi ?_ ⟨emb_lexProd_left e.1, emb_lexProd_left e.2⟩
  let s : L' ×ₗ U → I := fun z => p (ofLex z).1
  have hs : Monotone s := by
    intro z z' h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rcases Prod.Lex.lt_iff.1 hlt with h1 | ⟨h1, -⟩
      · exact hp h1.le
      · exact le_of_eq (congrArg p h1)
  refine hasCIWord_of_partition s hs (fun i => ?_)
  -- the fibre over `i` is `≡ (p⁻¹{i}) ×ₗ U`
  have hfib : Equi (s ⁻¹' {i}) ((p ⁻¹' {i}) ×ₗ U) := by
    refine ⟨Emb.ofStrictMono (fun z => toLex (⟨(ofLex z.1).1, z.2⟩, (ofLex z.1).2))
      (fun z z' h => ?_), Emb.ofStrictMono (fun w => ⟨toLex ((ofLex w).1.1, (ofLex w).2),
        (ofLex w).1.2⟩) (fun w w' h => ?_)⟩
    · rcases Prod.Lex.lt_iff.1 (show z.1 < z'.1 from h) with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨Subtype.ext h1, h2⟩)
    · rcases Prod.Lex.lt_iff.1 h with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨congrArg Subtype.val h1, h2⟩)
  refine HasCIWord.of_equi ?_ hfib.symm
  by_cases h2 : ∃ a b : (p ⁻¹' {i}), a ≠ b
  · exact hasCIWord_of_cutIndec (cutIndec_lexProd (hci i) h2)
  · push Not at h2
    by_cases hne : Nonempty (p ⁻¹' {i})
    · obtain ⟨p₀⟩ := hne
      exact hU.of_equi (equi_lexProd_unique p₀ (fun q => h2 q p₀)).symm
    · have : IsEmpty (p ⁻¹' {i}) := not_nonempty_iff.1 hne
      have : IsEmpty ((p ⁻¹' {i}) ×ₗ U) := ⟨fun z => isEmptyElim (ofLex z).1⟩
      exact hasCIWord_of_cutIndec cutIndec_of_isEmpty

/-- **Proposition 25.23 (a)/(c)** in `𝔉` form: if `L` is CI with at least two points,
`u · L ∈ 𝔉` for every `U`. -/
theorem hasCIWord_lexProd_of_cutIndec {L U : Type u} [LinearOrder L] [LinearOrder U]
    (hL : CutIndec L) (h2 : ∃ a b : L, a ≠ b) : HasCIWord (L ×ₗ U) :=
  hasCIWord_of_cutIndec (cutIndec_lexProd hL h2)

end LOEmb.Round19
