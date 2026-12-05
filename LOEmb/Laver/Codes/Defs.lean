import LOEmb.Laver.BQO.WTree
import LOEmb.Laver.Order.QLO
import LOEmb.Laver.Order.Ordinals
-- DEVIATION (imports): `InK.finSumK` needs that a code determines its realizer up to `≡`,
-- which uses Laver Lemmas 4.1/4.2 (`Codes/Unbounded`, `Codes/Shuffle`; neither imports this file).
import LOEmb.Laver.Codes.Unbounded
import LOEmb.Laver.Codes.Shuffle

/-!
# Codes: Laver's class `𝒦(Q)` coded by well-founded trees

Blueprint §5, C1 (`LOEmb/Laver/Codes/Defs.lean`).

Laver 1971, §4 (beginning of §4, the definitions preceding Lemma 4.1): the class `𝒦(Q)` is the
least class of `Q`-types containing the one-point types and closed under
* `(𝔘, κ)`-unbounded sums (`κ` regular): `Σ_{x < κ} φ_x` with `φ_x ∈ 𝔘 ⊆ 𝒦(Q)` such that every
  summand is embeddable in cofinally many later summands;
* `(𝔘, κ*)`-unbounded sums, the reverse version;
* `(𝔘, α, β)`-shuffles.
Each member `Φ` comes with a well-founded tree `T(Φ)` recording how it was built.

We do not form the class of order types; instead we define codes `Code Q = WTree Q Tag`
(leaves labelled by `Q`, inner nodes tagged by `Tag`) and a relation `Realizes T Φ`
("`Φ` is, up to mutual embeddability, the `Q`-type built according to `T`").

Shuffles (replacing Galvin's `η_{αβ}`, see blueprint §0): a `c α β`-node with children `T i`
is realized by `Φ ≡ Σ_{y ∈ M} Θ (M.lab y)` where `M` is an `I`-labelled order in `Cls α β`
that is universal for `Cls α β` orders with respect to the quasi-order `i ≼ j :↔ Θ i ≤ Θ j`.

Contents: `Tag` and its preorder, `Code`, `Realizes`, `InK` (membership in `𝒦(Q)`), realized
codes `RCode`, `FinSumK` ("finite sum of members of `𝒦(Q)`") and their basic properties.
-/

universe u v w

namespace Laver

open Cardinal QLO

/-- Node tags of codes. -/
inductive Tag : Type (u + 1)
  /-- `(𝔘,κ)`-unbounded sums -/
  | a : Cardinal.{u} → Tag
  /-- `(𝔘,κ*)`-unbounded sums -/
  | b : Cardinal.{u} → Tag
  /-- shuffles universal for `Cls α β` -/
  | c : Cardinal.{u} → Cardinal.{u} → Tag

/-- The order on tags: same constructor, componentwise `≤`. -/
inductive Tag.Le : Tag.{u} → Tag.{u} → Prop
  | a {κ κ' : Cardinal.{u}} : κ ≤ κ' → Le (.a κ) (.a κ')
  | b {κ κ' : Cardinal.{u}} : κ ≤ κ' → Le (.b κ) (.b κ')
  | c {α β γ δ : Cardinal.{u}} : α ≤ γ → β ≤ δ → Le (.c α β) (.c γ δ)

-- DEVIATION (presentation only): as for `QLO`, the `Preorder` instance is preceded by an `LE`
-- instance (same relation `Tag.Le`) and `Tag.le_def` is added, so that `≤` unfolds reliably.
instance : LE Tag.{u} := ⟨Tag.Le⟩

theorem Tag.le_def {t t' : Tag.{u}} : t ≤ t' ↔ Tag.Le t t' := Iff.rfl

instance : Preorder Tag.{u} where
  le_refl t := by
    cases t with
    | a κ => exact .a le_rfl
    | b κ => exact .b le_rfl
    | c α β => exact .c le_rfl le_rfl
  le_trans t₁ t₂ t₃ h₁ h₂ := by
    cases h₁ with
    | a h => cases h₂ with
      | a h' => exact .a (h.trans h')
    | b h => cases h₂ with
      | b h' => exact .b (h.trans h')
    | c h hh => cases h₂ with
      | c h' hh' => exact .c (h.trans h') (hh.trans hh')

/-- Codes: well-founded trees with leaves labelled in `Q` and nodes tagged by `Tag`
(Laver's trees `T(Φ)`). -/
abbrev Code (Q : Type w) : Type (max (u+1) w) := WTree.{u} Q Tag.{u}

/-- `Realizes T Φ`: the `Q`-type `Φ` is (up to `≡`) the member of `𝒦(Q)` described by the
code `T` (Laver §4, the definition of `𝒦(Q)` and of `T(Φ)`). -/
def Realizes {Q : Type w} [Preorder Q] : Code.{u} Q → QLO.{u} Q → Prop
  | .leaf q, Φ => LEquiv Φ (pt q)
  | .node (.a κ) I T, Φ => κ.IsRegular ∧ ∃ Θ : I → QLO.{u} Q, (∀ i, Realizes (T i) (Θ i)) ∧
      ∃ e : κ.ord.ToType → I, Function.Surjective e ∧
        (∀ x x₀, ∃ y, x₀ ≤ y ∧ Θ (e x) ≤ Θ (e y)) ∧ LEquiv Φ (sum _ (fun x => Θ (e x)))
  -- DEVIATION: the blueprint has `x₀ ≤ y` here. In `(κ.ord.ToType)ᵒᵈ` that means `y` lies
  -- *below* `x₀` in `κ.ord`, which is bounded (κ.ord.ToType has a least element, the top of
  -- the dual), so it would force every summand into the summand at the top of the dual; this
  -- is not Laver's `(𝔘,κ*)`-unbounded sum ("∃ Y, Card Y = κ, ∀ y ∈ Y, Φ_x ≤ Φ_y", Laver p. 102),
  -- and it breaks `realizes_dual`. Laver's condition is cofinality towards the unbounded
  -- (left) end of `κ*`, i.e. `y ≤ x₀` in the order of `(κ.ord.ToType)ᵒᵈ`.
  | .node (.b κ) I T, Φ => κ.IsRegular ∧ ∃ Θ : I → QLO.{u} Q, (∀ i, Realizes (T i) (Θ i)) ∧
      ∃ e : (κ.ord.ToType)ᵒᵈ → I, Function.Surjective e ∧
        (∀ x x₀, ∃ y, y ≤ x₀ ∧ Θ (e x) ≤ Θ (e y)) ∧ LEquiv Φ (sum _ (fun x => Θ (e x)))
  | .node (.c α β) I T, Φ => ℵ₀ < α ∧ ℵ₀ < β ∧ ∃ Θ : I → QLO.{u} Q, (∀ i, Realizes (T i) (Θ i)) ∧
      ∃ M : QLO.{u} I, Cls α β M.carrier ∧ LEquiv Φ (sum M.carrier (fun y => Θ (M.lab y))) ∧
        ∀ N : QLO.{u} I, Cls α β N.carrier → LEmb (fun i j => Θ i ≤ Θ j) N M

section

variable {Q : Type w} [Preorder Q]

/-- Membership in Laver's class `𝒦(Q)`. -/
def InK (Φ : QLO.{u} Q) : Prop := ∃ T : Code.{u} Q, Realizes T Φ

variable (Q) in
/-- Realized codes. -/
def RCode : Type (max (u+1) w) := {T : Code.{u} Q // ∃ Φ : QLO.{u} Q, Realizes T Φ}

/-- A chosen realizer of a realized code. -/
noncomputable def RCode.real (T : RCode.{u} Q) : QLO.{u} Q := T.property.choose

theorem RCode.realizes (T : RCode.{u} Q) : Realizes T.val T.real := T.property.choose_spec

/-- Laver: "`Φ` is a finite sum of members of `𝒦(Q)`". -/
def FinSumK (Φ : QLO.{u} Q) : Prop :=
  ∃ l : List (RCode.{u} Q), LEquiv Φ (QLO.lsum (l.map RCode.real))

theorem Realizes.of_lequiv {T : Code.{u} Q} {Φ Ψ : QLO.{u} Q} (h : Realizes T Φ)
    (e : LEquiv Φ Ψ) : Realizes T Ψ := by
  cases T with
  | leaf q => exact e.symm.trans h
  | node t I T =>
    cases t with
    | a κ =>
      obtain ⟨hκ, Θ, hΘ, e', hs, hu, hΦ⟩ := h
      exact ⟨hκ, Θ, hΘ, e', hs, hu, e.symm.trans hΦ⟩
    | b κ =>
      obtain ⟨hκ, Θ, hΘ, e', hs, hu, hΦ⟩ := h
      exact ⟨hκ, Θ, hΘ, e', hs, hu, e.symm.trans hΦ⟩
    | c α β =>
      obtain ⟨hα, hβ, Θ, hΘ, M, hM, hΦ, hU⟩ := h
      exact ⟨hα, hβ, Θ, hΘ, M, hM, e.symm.trans hΦ, hU⟩

/-- A code determines its realizer up to `≡` (local version of `realizes_lequiv` from
`Codes/Embed`, proved by structural induction on the code). -/
private theorem realizes_le_of_realizes {T : Code.{u} Q} {Φ Ψ : QLO.{u} Q}
    (hΦ : Realizes T Φ) (hΨ : Realizes T Ψ) : Φ ≤ Ψ := by
  induction T generalizing Φ Ψ with
  | leaf q =>
    have hΦ' : LEquiv Φ (pt q) := hΦ
    have hΨ' : LEquiv Ψ (pt q) := hΨ
    exact hΦ'.1.trans hΨ'.2
  | node t I T ih =>
    cases t with
    | a κ =>
      obtain ⟨hκr, Θ, hΘ, e, -, -, hΦ⟩ := hΦ
      obtain ⟨hκr', Θ', hΘ', e', hs', hu', hΨ⟩ := hΨ
      refine hΦ.1.trans ((unbounded_sum_le hκr hκr' le_rfl _ _ hu' (fun x => ?_)).trans hΨ.2)
      obtain ⟨y, hy⟩ := hs' (e x)
      exact ⟨y, ih (e x) (hΘ _) (hy ▸ hΘ' _)⟩
    | b κ =>
      obtain ⟨hκr, Θ, hΘ, e, -, -, hΦ⟩ := hΦ
      obtain ⟨hκr', Θ', hΘ', e', hs', hu', hΨ⟩ := hΨ
      refine hΦ.1.trans
        ((unbounded_sum_le_dual hκr hκr' le_rfl _ _ hu' (fun x => ?_)).trans hΨ.2)
      obtain ⟨y, hy⟩ := hs' (e x)
      exact ⟨y, ih (e x) (hΘ _) (hy ▸ hΘ' _)⟩
    | c α β =>
      obtain ⟨-, -, Θ, hΘ, M, hM, hΦ, -⟩ := hΦ
      obtain ⟨-, -, Θ', hΘ', M', -, hΨ, hU'⟩ := hΨ
      exact hΦ.1.trans ((shuffle_le le_rfl le_rfl Θ Θ' M M' hM hU'
        (fun i => ⟨i, ih i (hΘ i) (hΘ' i)⟩)).trans hΨ.2)

private theorem lequiv_add_empty (A : QLO.{u} Q) : LEquiv A (QLO.add A QLO.empty) := by
  refine ⟨⟨OrderEmbedding.ofStrictMono (β := (QLO.add A QLO.empty).carrier)
    (fun a => toLex (Sum.inl a)) (fun a b h => Sum.Lex.inl_lt_inl_iff.2 h), fun _ => le_rfl⟩,
    ⟨OrderEmbedding.ofStrictMono (α := (QLO.add A QLO.empty).carrier)
      (fun x => Sum.elim id PEmpty.elim (ofLex x)) ?_, ?_⟩⟩
  · rintro (a | x) (b | y) h
    · exact Sum.Lex.inl_lt_inl_iff.1 h
    · exact PEmpty.elim y
    · exact PEmpty.elim x
    · exact PEmpty.elim x
  · rintro (a | x)
    · exact le_rfl
    · exact PEmpty.elim x

theorem InK.finSumK {Φ : QLO.{u} Q} (h : InK Φ) : FinSumK Φ := by
  obtain ⟨T, hT⟩ := h
  let R : RCode.{u} Q := ⟨T, Φ, hT⟩
  refine ⟨[R], ?_⟩
  have hR : LEquiv Φ R.real :=
    ⟨realizes_le_of_realizes hT R.realizes, realizes_le_of_realizes R.realizes hT⟩
  exact hR.trans (lequiv_add_empty R.real)

-- DEVIATION: the blueprint only names `FinSumK.of_lequiv`, `FinSumK.add`, `finSumK_empty`,
-- `finSumK_pt`; the statements below are ours (the obvious ones).
theorem FinSumK.of_lequiv {Φ Ψ : QLO.{u} Q} (h : FinSumK Φ) (e : LEquiv Φ Ψ) : FinSumK Ψ := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, e.symm.trans hl⟩

theorem FinSumK.add {Φ Ψ : QLO.{u} Q} (hΦ : FinSumK Φ) (hΨ : FinSumK Ψ) :
    FinSumK (QLO.add Φ Ψ) := by
  obtain ⟨l, hl⟩ := hΦ
  obtain ⟨l', hl'⟩ := hΨ
  refine ⟨l ++ l', ?_⟩
  rw [List.map_append]
  exact (add_lequiv hl hl').trans (lsum_append _ _).lequiv.symm

theorem finSumK_empty : FinSumK (QLO.empty.{u} (Q := Q)) :=
  ⟨[], LEquiv.refl _⟩

theorem realizes_pt (q : Q) : Realizes (.leaf q) (QLO.pt.{u} q) := LEquiv.refl _

theorem finSumK_pt (q : Q) : FinSumK (QLO.pt.{u} q) :=
  InK.finSumK ⟨.leaf q, realizes_pt q⟩

/-- A `Q`-universal labelled order is itself in `𝒦` (used in `Main/Decomp`, Laver Thm 4.5). -/
theorem realizes_universal {α β : Cardinal.{u}} (Φ : QLO.{u} Q) (hα : ℵ₀ < α) (hβ : ℵ₀ < β)
    (hΦ : Cls α β Φ.carrier)
    (hU : ∀ N : QLO.{u} Q, Cls α β N.carrier → (∀ y, N.lab y ∈ Set.range Φ.lab) → N ≤ Φ) :
    Realizes (.node (.c α β) Φ.carrier (fun x => .leaf (Φ.lab x))) Φ := by
  refine ⟨hα, hβ, fun x => pt (Φ.lab x), fun x => realizes_pt _, ofLO Φ.carrier id, hΦ,
    (liso_sum_pt Φ).lequiv, ?_⟩
  intro N hN
  obtain ⟨f, hf⟩ := hU (N.relabel Φ.lab) hN (fun y => ⟨_, rfl⟩)
  exact ⟨f, fun y => pt_le_pt_iff.2 (hf y)⟩

end

end Laver
