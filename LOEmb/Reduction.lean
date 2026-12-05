import Mathlib

/-!
# Abstract rigidity reduction (Theorem 2.2 / 10.18)

For an arbitrary partial order `P` (in the application, `P = P_ω`, the poset of
bi-embeddability classes of countable linear orders):

1. `eq_refl_of_lemmaL` : if `P` is well-founded, `f` is an automorphism fixing `a` and `b`,
   and the only "twin pairs" (distinct elements with equal strict down-sets) are `{a,b}`,
   then `f = id`.
2. Normalization: the set `chainPart P` of elements whose principal down-set is a chain is
   invariant under every automorphism, and any automorphism-invariant well-founded chain is
   fixed pointwise (`fixes_of_invariant_chain`, `fixes_chainPart_above`).
3. `aut_eq_refl_or_rev` : `Aut(P) = {id, rev}` under the hypotheses
   (well-founded, Lemma L, minimal elements exactly `{a,b}`, `rev` an automorphism swapping them).
-/

namespace LOEmb.Reduction

variable {P : Type*} [PartialOrder P]

/-- Lemma L for `P` with exceptional pair `{a, b}`: the only twin pairs are `(a,b)`, `(b,a)`. -/
def LemmaL (a b : P) : Prop :=
  ∀ x y : P, x ≠ y → (∀ z, z < x ↔ z < y) → (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- An automorphism that fixes every element strictly below `x` maps `x` to a twin of `x`. -/
theorem downset_eq_of_fix_below (f : P ≃o P) (x : P) (h : ∀ z < x, f z = z) :
    ∀ z, z < f x ↔ z < x := by
  intro z
  constructor
  · intro hz
    have h1 : f.symm z < x := by
      have := (f.symm.lt_iff_lt).2 hz
      simpa using this
    have h2 : f (f.symm z) = f.symm z := h _ h1
    rw [OrderIso.apply_symm_apply] at h2
    rw [h2]; exact h1
  · intro hz
    have := (f.lt_iff_lt).2 hz
    rwa [h z hz] at this

/-- **(1) Rigidity from Lemma L.** -/
theorem eq_refl_of_lemmaL [WellFoundedLT P] {a b : P} (hL : LemmaL a b) (f : P ≃o P)
    (ha : f a = a) (hb : f b = b) : f = OrderIso.refl P := by
  have key : ∀ x, f x = x := by
    intro x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
      by_contra hne
      have hd := downset_eq_of_fix_below f x ih
      rcases hL (f x) x hne hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h2; exact hne hb
      · subst h2; exact hne ha
  ext x
  exact key x

/-! ### (2) Normalization -/

/-- Elements whose principal down-set `Iic x` is a chain. -/
def chainPart (P : Type*) [PartialOrder P] : Set P :=
  {x | IsChain (· ≤ ·) (Set.Iic x)}

theorem mem_chainPart_map (f : P ≃o P) (x : P) : f x ∈ chainPart P ↔ x ∈ chainPart P := by
  have aux : ∀ (g : P ≃o P) (x : P), x ∈ chainPart P → g x ∈ chainPart P := by
    intro g x hx u hu v hv huv
    have hu' : g.symm u ≤ x := by
      have := g.symm.monotone (show u ≤ g x from hu); simpa using this
    have hv' : g.symm v ≤ x := by
      have := g.symm.monotone (show v ≤ g x from hv); simpa using this
    have hne : g.symm u ≠ g.symm v := fun h => huv (g.symm.injective h)
    rcases hx hu' hv' hne with h | h
    · left; simpa using g.monotone h
    · right; simpa using g.monotone h
  refine ⟨fun h => ?_, aux f x⟩
  simpa using aux f.symm (f x) h

/-- **The chain part is invariant** under every automorphism. -/
theorem chainPart_invariant (f : P ≃o P) : f '' chainPart P = chainPart P := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_chainPart_map f x).2 hx
  · intro hy
    exact ⟨f.symm y, (mem_chainPart_map f _).1 (by simpa using hy), by simp⟩

/-- **Automorphisms of well-orders are trivial**, in the form needed: if `S` is a subset
mapped into itself by `f` and `f⁻¹`, linearly ordered and well-founded, then `f` fixes `S`
pointwise. -/
theorem fixes_of_invariant_chain (f : P ≃o P) (S : Set P)
    (hS : ∀ x, f x ∈ S ↔ x ∈ S) (hchain : IsChain (· ≤ ·) S) (hwf : S.WellFoundedOn (· < ·)) :
    ∀ x ∈ S, f x = x := by
  intro x hx
  refine hwf.induction (P := fun x => f x = x) hx (fun x hx ih => ?_)
  · by_contra hne
    rcases hchain ((hS x).2 hx) hx hne with h | h
    · -- f x < x
      have hlt : f x < x := lt_of_le_of_ne h hne
      have := ih (f x) ((hS x).2 hx) hlt
      exact hne (f.injective this)
    · -- x < f x
      have hlt : x < f x := lt_of_le_of_ne h (Ne.symm hne)
      have hs : f.symm x ∈ S := (hS _).1 (by simpa using hx)
      have hlt' : f.symm x < x := by
        have := (f.symm.lt_iff_lt).2 hlt; simpa using this
      have := ih (f.symm x) hs hlt'
      rw [OrderIso.apply_symm_apply] at this
      apply hne
      calc f x = f (f.symm x) := by rw [← this]
        _ = x := by simp

/-- Same statement, phrased via Mathlib: a well-order has a unique automorphism. -/
theorem orderIso_wellOrder_eq_refl {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (g : α ≃o α) : g = OrderIso.refl α :=
  Subsingleton.elim _ _

/-- **(2) Normalization step.** If `c` is fixed by `f` and the part of `chainPart P` above
`c` is a well-founded chain, then `f` fixes it pointwise. -/
theorem fixes_chainPart_above (f : P ≃o P) (c : P) (hc : f c = c)
    (hchain : IsChain (· ≤ ·) {x | x ∈ chainPart P ∧ c ≤ x})
    (hwf : {x | x ∈ chainPart P ∧ c ≤ x}.WellFoundedOn (· < ·)) :
    ∀ x, x ∈ chainPart P → c ≤ x → f x = x := by
  intro x hx hcx
  refine fixes_of_invariant_chain f _ ?_ hchain hwf x ⟨hx, hcx⟩
  intro y
  show (f y ∈ chainPart P ∧ c ≤ f y) ↔ (y ∈ chainPart P ∧ c ≤ y)
  rw [mem_chainPart_map]
  have hc' : f.symm c = c := by rw [OrderIso.symm_apply_eq]; exact hc.symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := f.symm.monotone h2
    rwa [hc', OrderIso.symm_apply_apply] at this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hc ▸ f.monotone h2⟩

/-! ### (3) `Aut(P) = {id, rev}` -/

theorem isMin_map (f : P ≃o P) {x : P} (hx : IsMin x) : IsMin (f x) := by
  intro y hy
  have : f.symm y ≤ x := by have := f.symm.monotone hy; simpa using this
  have h2 := hx this
  have := f.monotone h2
  simpa using this

/-- **(3) Abstract form of `Aut(P_ω) = {id, rev}`.** -/
theorem aut_eq_refl_or_rev [WellFoundedLT P] {a b : P} (hL : LemmaL a b)
    (hmin : ∀ x, IsMin x ↔ x = a ∨ x = b)
    (rev : P ≃o P) (hra : rev a = b) (hrb : rev b = a) (f : P ≃o P) :
    f = OrderIso.refl P ∨ f = rev := by
  have hfa : f a = a ∨ f a = b := (hmin _).1 (isMin_map f ((hmin a).2 (Or.inl rfl)))
  have hfb : f b = a ∨ f b = b := (hmin _).1 (isMin_map f ((hmin b).2 (Or.inr rfl)))
  by_cases hab : a = b
  · subst hab
    left
    have : f a = a := by rcases hfa with h | h <;> exact h
    exact eq_refl_of_lemmaL hL f this this
  rcases hfa with hfa | hfa
  · left
    rcases hfb with hfb | hfb
    · exact absurd (f.injective (hfa.trans hfb.symm)) hab
    · exact eq_refl_of_lemmaL hL f hfa hfb
  · right
    rcases hfb with hfb | hfb
    · -- g = f ∘ rev fixes a and b, so f = rev⁻¹; and rev ∘ rev fixes a, b so rev⁻¹ = rev
      have hg := eq_refl_of_lemmaL hL (rev.trans f) (by simp [hra, hfb]) (by simp [hrb, hfa])
      have hrr := eq_refl_of_lemmaL hL (rev.trans rev) (by simp [hra, hrb]) (by simp [hra, hrb])
      ext x
      have e1 : f (rev (rev x)) = rev x := by
        simpa using congrArg (fun g : P ≃o P => g (rev x)) hg
      have e2 : rev (rev x) = x := by simpa using congrArg (fun g : P ≃o P => g x) hrr
      rw [e2] at e1
      exact e1
    · exact absurd (f.injective (hfa.trans hfb.symm)) hab

/-- `rev` is a nontrivial automorphism when `a ≠ b`, so `Aut(P)` has exactly two elements. -/
theorem rev_ne_refl {a b : P} (hab : a ≠ b) (rev : P ≃o P) (hra : rev a = b) :
    rev ≠ OrderIso.refl P := by
  intro h
  apply hab
  rw [← hra, h]; rfl

end LOEmb.Reduction

