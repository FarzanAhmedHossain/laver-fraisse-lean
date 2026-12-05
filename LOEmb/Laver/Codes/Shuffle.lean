import LOEmb.Laver.Order.QLO
import LOEmb.Laver.Order.Ordinals

/-!
# Shuffles: Laver Lemma 4.2

Blueprint §5, C3 (`LOEmb/Laver/Codes/Shuffle.lean`).

Laver 1971, Lemma 4.2: if `Φ` is a `(𝔘, α, β)`-shuffle, `Ψ` a `(𝔙, γ, δ)`-shuffle with
`⟨α, β⟩ ≤ ⟨γ, δ⟩` and every member of `𝔘` embeds into a member of `𝔙`, then `Φ ≤ Ψ`.

In our formalization (blueprint §0) a shuffle is a sum `Σ_{y ∈ M} Θ (M.lab y)` over an
`I`-labelled base `M ∈ Cls α β`, and the target base `M'` is universal for `Cls γ δ` with respect
to `j ≼ j' :↔ Θ' j ≤ Θ' j'`. Since `Cls` is monotone in `(α, β)`, the lemma is immediate:
relabel `M` along a choice `σ` with `Θ i ≤ Θ' (σ i)` and use universality of `M'`.
-/

universe u v w

namespace Laver

open Cardinal

/-- Laver Lemma 4.2. -/
theorem shuffle_le {Q : Type v} [Preorder Q] {I J : Type u} {α β γ δ : Cardinal.{u}}
    (hαγ : α ≤ γ) (hβδ : β ≤ δ)
    (Θ : I → QLO.{u} Q) (Θ' : J → QLO.{u} Q) (M : QLO.{u} I) (M' : QLO.{u} J)
    (hM : Cls α β M.carrier)
    (hU : ∀ N : QLO.{u} J, Cls γ δ N.carrier → QLO.LEmb (fun i j => Θ' i ≤ Θ' j) N M')
    (hΘ : ∀ i, ∃ j, Θ i ≤ Θ' j) :
    QLO.sum M.carrier (fun y => Θ (M.lab y)) ≤ QLO.sum M'.carrier (fun y => Θ' (M'.lab y)) := by
  choose σ hσ using hΘ
  obtain ⟨g, hg⟩ := hU (M.relabel σ) (hM.mono hαγ hβδ)
  exact QLO.sum_le_sum g _ _ (fun y => (hσ (M.lab y)).trans (hg y))

end Laver
