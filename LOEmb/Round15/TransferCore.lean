import Mathlib

namespace TransferCore

variable {α : Type*} [PartialOrder α]

/-- Order-theoretic core of the Turing-rigidity architecture: if a set `G` of automorphisms is
closed under inverses and every member is "one-sidedly decreasing" on a set `K`, then every
member fixes `K` pointwise. No invariance of `K` is needed. -/
theorem fix_of_oneSided (G : Set (α ≃o α)) (hG : ∀ f ∈ G, f.symm ∈ G) (K : Set α)
    (h : ∀ f ∈ G, ∀ x ∈ K, f x ≤ x) : ∀ f ∈ G, ∀ x ∈ K, f x = x := by
  intro f hf x hx
  apply le_antisymm (h f hf x hx)
  have h1 : f.symm x ≤ x := h f.symm (hG f hf) x hx
  have h2 : f (f.symm x) ≤ f x := f.monotone h1
  simpa using h2

/-- Comparability principle: on a well-founded set `D` that is invariant under `f` and `f⁻¹`,
if `f x` is comparable with `x` for every `x ∈ D`, then `f` fixes `D` pointwise. -/
theorem fix_of_comparable (f : α ≃o α) (D : Set α)
    (hwf : WellFounded (fun a b : D => (a : α) < b))
    (hD : ∀ x ∈ D, f x ∈ D) (hD' : ∀ x ∈ D, f.symm x ∈ D)
    (hcmp : ∀ x ∈ D, f x ≤ x ∨ x ≤ f x) : ∀ x ∈ D, f x = x := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0, hne0⟩ := hne
  let B : Set D := {y | f (y : α) ≠ y}
  have hB : B.Nonempty := ⟨⟨x0, hx0⟩, hne0⟩
  obtain ⟨m, hmB, hmin⟩ := hwf.has_min B hB
  have hfix : ∀ y ∈ D, y < (m : α) → f y = y := by
    intro y hy hlt
    by_contra hy'
    exact hmin ⟨y, hy⟩ hy' hlt
  rcases hcmp m m.2 with hle | hle
  · have hlt : f (m : α) < m := lt_of_le_of_ne hle hmB
    have := hfix (f m) (hD m m.2) hlt
    exact hmB (f.injective this)
  · have hlt : (m : α) < f m := lt_of_le_of_ne hle (Ne.symm hmB)
    have hlt' : f.symm (m : α) < m := by
      have := f.symm.strictMono hlt
      simpa using this
    have := hfix (f.symm m) (hD' m m.2) hlt'
    have h3 : (m : α) = f.symm m := by simpa using this
    apply hmB
    calc f (m : α) = f (f.symm m) := by rw [← h3]
      _ = m := by simp

end TransferCore

#print axioms TransferCore.fix_of_oneSided
#print axioms TransferCore.fix_of_comparable
