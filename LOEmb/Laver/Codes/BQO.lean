import LOEmb.Laver.Codes.Embed
import LOEmb.Laver.BQO.Trees
import LOEmb.Laver.BQO.Ramsey

/-!
# Codes are bqo: Laver Cor 4.4

Blueprint §5, C5 (`LOEmb/Laver/Codes/BQO.lean`).

Laver 1971, Corollary 4.4: if `Q` is bqo then `𝒦(Q)` is bqo. The tags form a bqo (they reflect
into `Cardinal ⊕ (Cardinal ⊕ (Cardinal × Cardinal))`), so codes are bqo by Theorem W
(`WTree.bqo`, replacing Laver's Thm 2.2 / 2.3), realized codes are bqo as a subtype, and
`𝒦(Q)` itself is bqo because codes embed like their realizers (Laver Thm 4.3,
`realizes_mono`).
-/

universe u v w

namespace Laver

open Cardinal

/-- Tags are bqo. -/
theorem Tag.bqo : BQO Tag.{u} := by
  let σ : Tag.{u} → Cardinal.{u} ⊕ (Cardinal.{u} ⊕ (Cardinal.{u} × Cardinal.{u})) := fun t =>
    match t with
    | .a κ => .inl κ
    | .b κ => .inr (.inl κ)
    | .c α β => .inr (.inr (α, β))
  refine IsBQO.of_reflect σ ?_
    (BQO.sum bqo_cardinal (BQO.sum bqo_cardinal (BQO.prod bqo_cardinal bqo_cardinal)))
  intro x y h
  cases x <;> cases y <;> simp [σ] at h
  · exact .a h
  · exact .b h
  · exact .c h.1 h.2

theorem code_bqo {Q : Type w} [Preorder Q] (hQ : BQO Q) : BQO (Code.{u} Q) :=
  WTree.bqo (BQO.sum hQ Tag.bqo)

theorem rcode_bqo {Q : Type w} [Preorder Q] (hQ : BQO Q) : BQO (RCode.{u} Q) :=
  (code_bqo hQ).subtype _

/-- Laver Cor 4.4. -/
theorem K_bqo {Q : Type w} [Preorder Q] (hQ : BQO Q) : BQO {Φ : QLO.{u} Q // InK Φ} :=
  IsBQO.of_reflect (r := ((· ≤ ·) : RCode.{u} Q → RCode.{u} Q → Prop))
    (fun Φ => ⟨Φ.property.choose, Φ.val, Φ.property.choose_spec⟩)
    (fun Φ Ψ h => realizes_mono h Φ.property.choose_spec Ψ.property.choose_spec) (rcode_bqo hQ)

-- DEVIATION: the binders `{Q : Type w} [Preorder Q]` are spelled out (elided in the blueprint).
theorem rcode_wqo {Q : Type w} [Preorder Q] (hQ : BQO Q) :
    WellQuasiOrdered (α := RCode.{u} Q) (· ≤ ·) :=
  (rcode_bqo hQ).wellQuasiOrdered

end Laver
