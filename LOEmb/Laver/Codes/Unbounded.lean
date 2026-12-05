import LOEmb.Laver.Order.QLO
import LOEmb.Laver.Order.Ordinals

/-!
# Unbounded sums: Laver Lemma 4.1

Blueprint §5, C2 (`LOEmb/Laver/Codes/Unbounded.lean`).

Laver 1971, Lemma 4.1: let `κ ≤ δ` be regular, `Φ = Σ_{x < κ} A x` an unbounded sum and
`Ψ = Σ_{y < δ} B y` a `(𝔘, δ)`-unbounded sum (every summand embeds into cofinally many later
ones). If every `A x` embeds into some `B y`, then `Φ ≤ Ψ`; likewise for the reverse sums
(`κ*`, `δ*`).

Proof plan: transfinite recursion on `x < κ` choosing `g x ≥` a strict upper bound of the
earlier values (exists since `#(Iio x) < κ ≤ δ`, `δ` regular) with `A x ≤ B (g x)`; then
`QLO.sum_le_sum`. The dual version follows via `QLO.dual` and `QLO.dual_sum`.
-/

universe u v w

namespace Laver

open Cardinal

/-- Core of Laver Lemma 4.1: a strictly monotone choice function into a regular `δ`. -/
private theorem exists_strictMono_aux {κ δ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hδ : δ.IsRegular)
    (hκδ : κ ≤ δ) (P : κ.ord.ToType → δ.ord.ToType → Prop)
    (h : ∀ x y₀, ∃ y, y₀ ≤ y ∧ P x y) :
    ∃ g : κ.ord.ToType → δ.ord.ToType, StrictMono g ∧ ∀ x, P x (g x) := by
  classical
  have hub : ∀ (x : κ.ord.ToType) (r : ∀ x', x' < x → δ.ord.ToType),
      ∃ y, ∀ z ∈ Set.range (fun x' : Set.Iio x => r x'.1 x'.2), z < y := by
    intro x r
    apply bounded_of_mk_lt hδ
    exact lt_of_lt_of_le (lt_of_le_of_lt Cardinal.mk_range_le (mk_Iio_lt hκ x)) hκδ
  let F : ∀ x, (∀ x', x' < x → δ.ord.ToType) → δ.ord.ToType :=
    fun x r => Classical.choose (h x (Classical.choose (hub x r)))
  let g := (wellFounded_lt (α := κ.ord.ToType)).fix F
  have hg : ∀ x, g x = F x (fun x' _ => g x') := fun x =>
    (wellFounded_lt (α := κ.ord.ToType)).fix_eq F x
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    rw [hg b]
    have h1 := (Classical.choose_spec (h b (Classical.choose (hub b fun x' _ => g x')))).1
    have h2 := Classical.choose_spec (hub b fun x' _ => g x') (g a) ⟨⟨a, hab⟩, rfl⟩
    exact lt_of_lt_of_le h2 h1
  · intro x
    rw [hg x]
    exact (Classical.choose_spec (h x (Classical.choose (hub x fun x' _ => g x')))).2

/-- Laver Lemma 4.1, `(𝔘, κ)`-unbounded sums. -/
theorem unbounded_sum_le {Q : Type v} [Preorder Q] {κ δ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hδ : δ.IsRegular) (hκδ : κ ≤ δ) (A : κ.ord.ToType → QLO.{u} Q)
    (B : δ.ord.ToType → QLO.{u} Q)
    (hB : ∀ y y₀, ∃ y', y₀ ≤ y' ∧ B y ≤ B y') (hAB : ∀ x, ∃ y, A x ≤ B y) :
    QLO.sum _ A ≤ QLO.sum _ B := by
  obtain ⟨g, hg, hP⟩ := exists_strictMono_aux hκ.aleph0_le hδ hκδ (fun x y => A x ≤ B y)
    (fun x y₀ => by
      obtain ⟨y, hy⟩ := hAB x
      obtain ⟨y', hy', hB'⟩ := hB y y₀
      exact ⟨y', hy', hy.trans hB'⟩)
  exact QLO.sum_le_sum (OrderEmbedding.ofStrictMono g hg) A B hP

-- DEVIATION: the blueprint elides the binders `(hκ hδ hκδ)`; they are as in `unbounded_sum_le`.
-- DEVIATION: `hB` reads `y' ≤ y₀` (blueprint: `y₀ ≤ y'`): unboundedness of a `(𝔘,δ*)`-sum is
-- towards the unbounded left end of `δ*`, i.e. downwards in `(δ.ord.ToType)ᵒᵈ`; this matches
-- the corrected b-clause of `Realizes` (see `Codes/Defs.lean`) and Laver's definition.
/-- Laver Lemma 4.1, `(𝔘, κ*)`-unbounded sums. -/
theorem unbounded_sum_le_dual {Q : Type v} [Preorder Q] {κ δ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hδ : δ.IsRegular) (hκδ : κ ≤ δ) (A : (κ.ord.ToType)ᵒᵈ → QLO.{u} Q)
    (B : (δ.ord.ToType)ᵒᵈ → QLO.{u} Q) (hB : ∀ y y₀, ∃ y', y' ≤ y₀ ∧ B y ≤ B y')
    (hAB : ∀ x, ∃ y, A x ≤ B y) : QLO.sum _ A ≤ QLO.sum _ B := by
  obtain ⟨g, hg, hP⟩ := exists_strictMono_aux hκ.aleph0_le hδ hκδ
    (fun x y => A (OrderDual.toDual x) ≤ B (OrderDual.toDual y))
    (fun x y₀ => by
      obtain ⟨y, hy⟩ := hAB (OrderDual.toDual x)
      obtain ⟨y', hy', hB'⟩ := hB y (OrderDual.toDual y₀)
      exact ⟨OrderDual.ofDual y', hy', hy.trans hB'⟩)
  exact QLO.sum_le_sum
    (OrderEmbedding.ofStrictMono (fun x => OrderDual.toDual (g (OrderDual.ofDual x)))
      (fun a b hab => hg hab)) A B (fun x => hP (OrderDual.ofDual x))

end Laver
