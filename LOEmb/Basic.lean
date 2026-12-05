import Mathlib

/-!
# Basic definitions for embeddability of linear orders

Shared definitions for the `LOEmb` project.

* `Emb α β` : `α` order-embeds into `β` (`α ≤ β` in the report).
* `Equi α β` : mutual embeddability (`α ≡ β`).
* ordered sums `α ⊕ₗ β` (Mathlib's `Lex (α ⊕ β)`), the one-point order `Pt`.
* reversal via `OrderDual`.
* `Scattered α := ¬ Emb ℚ α`.
* indexed lexicographic sums `Σₗ i, A i`.
* `Indec`, `RightIndec`, `LeftIndec`.
-/

universe u v w x

namespace LOEmb

open Sum OrderDual

/-! ## Embeddability -/

/-- `α` embeds (as a linear order) into `β`. -/
def Emb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Nonempty (α ↪o β)

/-- Mutual embeddability. -/
def Equi (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Emb α β ∧ Emb β α

section Emb

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

theorem Emb.of (f : α ↪o β) : Emb α β := ⟨f⟩

theorem Emb.ofIso (e : α ≃o β) : Emb α β := ⟨e.toOrderEmbedding⟩

@[refl] theorem Emb.refl (α : Type u) [LinearOrder α] : Emb α α := ⟨(OrderIso.refl α).toOrderEmbedding⟩

theorem Emb.trans (h₁ : Emb α β) (h₂ : Emb β γ) : Emb α γ :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨f.trans g⟩

theorem Emb.ofStrictMono (f : α → β) (hf : StrictMono f) : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono f hf⟩

/-- A nonempty target is needed for anything to embed nonempty orders. -/
theorem Emb.nonempty (h : Emb α β) [Nonempty α] : Nonempty β :=
  let ⟨f⟩ := h; ⟨f (Classical.arbitrary α)⟩

theorem Emb.of_isEmpty [IsEmpty α] : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono (fun a => isEmptyElim a) (fun a => isEmptyElim a)⟩

@[refl] theorem Equi.refl (α : Type u) [LinearOrder α] : Equi α α := ⟨Emb.refl α, Emb.refl α⟩

theorem Equi.symm (h : Equi α β) : Equi β α := ⟨h.2, h.1⟩

theorem Equi.trans (h₁ : Equi α β) (h₂ : Equi β γ) : Equi α γ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem Equi.ofIso (e : α ≃o β) : Equi α β := ⟨Emb.ofIso e, Emb.ofIso e.symm⟩

theorem Equi.emb_left (h : Equi α β) : Emb α γ ↔ Emb β γ :=
  ⟨fun h' => h.2.trans h', fun h' => h.1.trans h'⟩

theorem Equi.emb_right (h : Equi β γ) : Emb α β ↔ Emb α γ :=
  ⟨fun h' => h'.trans h.1, fun h' => h'.trans h.2⟩

end Emb

/-! ## Reversal -/

section Dual

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

theorem Emb.dual (h : Emb α β) : Emb αᵒᵈ βᵒᵈ := let ⟨f⟩ := h; ⟨f.dual⟩

theorem emb_dual_iff : Emb αᵒᵈ βᵒᵈ ↔ Emb α β :=
  ⟨fun h => h.dual, fun h => h.dual⟩

theorem Equi.dual (h : Equi α β) : Equi αᵒᵈ βᵒᵈ := ⟨h.1.dual, h.2.dual⟩

theorem equi_dual_iff : Equi αᵒᵈ βᵒᵈ ↔ Equi α β :=
  ⟨fun h => h.dual, fun h => h.dual⟩

/-- Moving a reversal across `Emb`. -/
theorem emb_dual_right : Emb α βᵒᵈ ↔ Emb αᵒᵈ β :=
  ⟨fun ⟨f⟩ => ⟨f.dual⟩, fun ⟨f⟩ => ⟨f.dual⟩⟩

theorem emb_dual_left : Emb αᵒᵈ β ↔ Emb α βᵒᵈ := emb_dual_right.symm

end Dual

/-! ## Ordered sums and the one-point order -/

/-- The one-point linear order (`1` in the report). -/
abbrev Pt : Type := Unit

section Sum

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Left summand inclusion `α ↪o α ⊕ₗ β`. -/
def inlEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : α ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun a => toLex (inl a)) Lex.inl_strictMono

/-- Right summand inclusion `β ↪o α ⊕ₗ β`. -/
def inrEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : β ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun b => toLex (inr b)) Lex.inr_strictMono

/-- Functoriality of `⊕ₗ` with respect to order embeddings. -/
def sumLexMapEmb (f : α ↪o γ) (g : β ↪o δ) : α ⊕ₗ β ↪o γ ⊕ₗ δ :=
  OrderEmbedding.ofStrictMono (fun x => toLex (Sum.map f g (ofLex x))) <| by
    rintro (a | b) (a' | b') h
    · exact Lex.inl_strictMono (f.strictMono (Lex.inl_lt_inl_iff.1 h))
    · exact Lex.inl_lt_inr _ _
    · exact absurd h Lex.not_inr_lt_inl
    · exact Lex.inr_strictMono (g.strictMono (Lex.inr_lt_inr_iff.1 h))

theorem emb_sum_left : Emb α (α ⊕ₗ β) := ⟨inlEmb α β⟩

theorem emb_sum_right : Emb β (α ⊕ₗ β) := ⟨inrEmb α β⟩

theorem Emb.sum_left (h : Emb α γ) : Emb α (γ ⊕ₗ β) := h.trans emb_sum_left

theorem Emb.sum_right (h : Emb α γ) : Emb α (β ⊕ₗ γ) := h.trans emb_sum_right

theorem Emb.sum (h₁ : Emb α γ) (h₂ : Emb β δ) : Emb (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨sumLexMapEmb f g⟩

/-- Monotonicity in the left argument. -/
theorem Emb.sum_mono_left (h : Emb α γ) : Emb (α ⊕ₗ β) (γ ⊕ₗ β) := h.sum (Emb.refl β)

/-- Monotonicity in the right argument. -/
theorem Emb.sum_mono_right (h : Emb β δ) : Emb (α ⊕ₗ β) (α ⊕ₗ δ) := (Emb.refl α).sum h

theorem Equi.sum (h₁ : Equi α γ) (h₂ : Equi β δ) : Equi (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  ⟨h₁.1.sum h₂.1, h₁.2.sum h₂.2⟩

/-- Associativity (an actual order isomorphism). -/
theorem equi_sum_assoc : Equi ((α ⊕ₗ β) ⊕ₗ γ) (α ⊕ₗ (β ⊕ₗ γ)) :=
  Equi.ofIso (OrderIso.sumLexAssoc α β γ)

/-- Reversal of a sum: `(α + β)* ≅ β* + α*`. -/
theorem equi_sum_dual : Equi (α ⊕ₗ β)ᵒᵈ (βᵒᵈ ⊕ₗ αᵒᵈ) :=
  Equi.ofIso (OrderIso.sumLexDualAntidistrib α β)

theorem emb_pt_iff : Emb Pt α ↔ Nonempty α :=
  ⟨fun h => h.nonempty, fun ⟨a⟩ =>
    ⟨OrderEmbedding.ofStrictMono (fun _ => a) (fun x y h => absurd h (Subsingleton.elim x y).not_lt)⟩⟩

theorem emb_pt_sum_left : Emb α (α ⊕ₗ Pt) := emb_sum_left

theorem emb_pt_sum_right : Emb α (Pt ⊕ₗ α) := emb_sum_right

end Sum

/-! ## Scattered orders -/

/-- A linear order is scattered if `ℚ` does not embed in it. -/
def Scattered (α : Type u) [LinearOrder α] : Prop := ¬ Emb ℚ α

section Scattered

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

theorem Scattered.of_emb (hβ : Scattered β) (h : Emb α β) : Scattered α :=
  fun hq => hβ (hq.trans h)

theorem Equi.scattered_iff (h : Equi α β) : Scattered α ↔ Scattered β :=
  ⟨fun hα => hα.of_emb h.2, fun hβ => hβ.of_emb h.1⟩

theorem emb_rat_dual_iff : Emb ℚ αᵒᵈ ↔ Emb ℚ α :=
  ⟨fun h => (Emb.ofIso (OrderIso.neg ℚ)).trans (emb_dual_right.1 h),
   fun h => (Emb.ofIso (OrderIso.neg ℚ)).trans h.dual⟩

theorem scattered_dual_iff : Scattered αᵒᵈ ↔ Scattered α :=
  not_congr emb_rat_dual_iff

end Scattered

/-! ## Indexed lexicographic sums -/

section Sigma

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

/-- Inclusion of the block `A i` into `Σₗ i, A i`. -/
def blockEmb (A : I → Type w) [∀ i, LinearOrder (A i)] (i : I) : A i ↪o Σₗ i, A i :=
  OrderEmbedding.ofStrictMono (fun a => toLex (⟨i, a⟩ : Σ i, A i)) fun _ _ h =>
    Sigma.Lex.right _ _ h

/-- General map of indexed sums: an embedding of index sets together with
blockwise embeddings `A i ↪o B (f i)`. -/
def sigmaLexMapEmb {A : I → Type w} {B : J → Type x} [∀ i, LinearOrder (A i)]
    [∀ j, LinearOrder (B j)] (f : I ↪o J) (g : ∀ i, A i ↪o B (f i)) :
    (Σₗ i, A i) ↪o Σₗ j, B j :=
  OrderEmbedding.ofStrictMono
    (fun x => toLex (⟨f (ofLex x).1, g (ofLex x).1 (ofLex x).2⟩ : Σ j, B j)) <| by
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ (f.strictMono h)
    · exact Sigma.Lex.right _ _ ((g i).strictMono h)

variable {A : I → Type w} [∀ i, LinearOrder (A i)]

theorem emb_block (i : I) : Emb (A i) (Σₗ i, A i) := ⟨blockEmb A i⟩

theorem Emb.to_sigma {α : Type x} [LinearOrder α] {i : I} (h : Emb α (A i)) :
    Emb α (Σₗ i, A i) := h.trans (emb_block i)

/-- Monotone reindexing: restricting an indexed sum along an embedding of index sets. -/
theorem emb_sigma_reindex (f : J ↪o I) : Emb (Σₗ j, A (f j)) (Σₗ i, A i) :=
  ⟨sigmaLexMapEmb f fun j => (OrderIso.refl (A (f j))).toOrderEmbedding⟩

/-- Blockwise monotonicity of indexed sums. -/
theorem Emb.sigma {B : I → Type x} [∀ i, LinearOrder (B i)] (h : ∀ i, Emb (A i) (B i)) :
    Emb (Σₗ i, A i) (Σₗ i, B i) :=
  ⟨sigmaLexMapEmb (OrderIso.refl I).toOrderEmbedding fun i => (h i).some⟩

/-- Combined: index embedding plus blockwise embeddings. -/
theorem Emb.sigma_map {B : J → Type x} [∀ j, LinearOrder (B j)] (f : I ↪o J)
    (h : ∀ i, Emb (A i) (B (f i))) : Emb (Σₗ i, A i) (Σₗ j, B j) :=
  ⟨sigmaLexMapEmb f fun i => (h i).some⟩

end Sigma

/-! ## Indecomposability -/

/-- Strong indecomposability: whenever `α` embeds in a sum `β + γ` (of `Type` linear orders),
it embeds in `β` or in `γ`. -/
def Indec (α : Type u) [LinearOrder α] : Prop :=
  ∀ (β γ : Type) [LinearOrder β] [LinearOrder γ], Emb α (β ⊕ₗ γ) → Emb α β ∨ Emb α γ

/-- `α` embeds in every nonempty final segment (upper set) of itself. -/
def RightIndec (α : Type u) [LinearOrder α] : Prop :=
  ∀ S : Set α, IsUpperSet S → S.Nonempty → Emb α S

/-- `α` embeds in every nonempty initial segment (lower set) of itself. -/
def LeftIndec (α : Type u) [LinearOrder α] : Prop :=
  ∀ S : Set α, IsLowerSet S → S.Nonempty → Emb α S

section Indec

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

theorem Indec.of_equi (hα : Indec α) (h : Equi α β) : Indec β := by
  intro γ δ _ _ hβ
  rcases hα γ δ (h.1.trans hβ) with h' | h'
  · exact Or.inl (h.2.trans h')
  · exact Or.inr (h.2.trans h')

theorem Indec.dual (hα : Indec α) : Indec αᵒᵈ := by
  intro γ δ _ _ h
  have h' : Emb α (δᵒᵈ ⊕ₗ γᵒᵈ) := (emb_dual_left.1 h).trans equi_sum_dual.1
  rcases hα _ _ h' with h'' | h''
  · exact Or.inr (emb_dual_left.2 h'')
  · exact Or.inl (emb_dual_left.2 h'')

theorem indec_dual_iff : Indec αᵒᵈ ↔ Indec α :=
  ⟨fun h => h.dual.of_equi (Equi.ofIso (OrderIso.dualDual α).symm), Indec.dual⟩

theorem indec_pt : Indec Pt := by
  intro β γ _ _ ⟨f⟩
  match h : ofLex (f ()) with
  | inl b => exact Or.inl (emb_pt_iff.2 ⟨b⟩)
  | inr c => exact Or.inr (emb_pt_iff.2 ⟨c⟩)

theorem rightIndec_dual_iff : RightIndec αᵒᵈ ↔ LeftIndec α := by
  constructor
  · intro h S hS hne
    have := h (toDual ⁻¹' S) (isUpperSet_preimage_toDual_iff.2 hS) hne
    obtain ⟨f⟩ := this
    exact ⟨f.dual⟩
  · intro h S hS hne
    have := h (ofDual ⁻¹' S) (isLowerSet_preimage_ofDual_iff.2 hS) hne
    obtain ⟨f⟩ := this
    exact ⟨f.dual⟩

theorem leftIndec_dual_iff : LeftIndec αᵒᵈ ↔ RightIndec α := by
  constructor
  · intro h S hS hne
    have := h (toDual ⁻¹' S) (isLowerSet_preimage_toDual_iff.2 hS) hne
    obtain ⟨f⟩ := this
    exact ⟨f.dual⟩
  · intro h S hS hne
    have := h (ofDual ⁻¹' S) (isUpperSet_preimage_ofDual_iff.2 hS) hne
    obtain ⟨f⟩ := this
    exact ⟨f.dual⟩

/-- An embedding into `β ⊕ₗ γ` whose image misses the right summand factors through `β`. -/
theorem emb_of_forall_inl {δ : Type w} {β γ : Type v} [LinearOrder δ] [LinearOrder β]
    [LinearOrder γ] (f : δ ↪o β ⊕ₗ γ) (hf : ∀ d, ∃ b, ofLex (f d) = inl b) : Emb δ β := by
  choose g hg using hf
  refine Emb.ofStrictMono g fun a a' h => ?_
  have := f.strictMono h
  rw [← toLex_ofLex (f a), ← toLex_ofLex (f a'), hg, hg] at this
  exact Lex.inl_lt_inl_iff.1 this

theorem emb_of_forall_inr {δ : Type w} {β γ : Type v} [LinearOrder δ] [LinearOrder β]
    [LinearOrder γ] (f : δ ↪o β ⊕ₗ γ) (hf : ∀ d, ∃ c, ofLex (f d) = inr c) : Emb δ γ := by
  choose g hg using hf
  refine Emb.ofStrictMono g fun a a' h => ?_
  have := f.strictMono h
  rw [← toLex_ofLex (f a), ← toLex_ofLex (f a'), hg, hg] at this
  exact Lex.inr_lt_inr_iff.1 this

/-- A right-indecomposable order is (strongly) indecomposable. -/
theorem RightIndec.indec (h : RightIndec α) : Indec α := by
  intro β γ _ _ ⟨f⟩
  let S : Set α := {a | ∃ c, ofLex (f a) = inr c}
  have hS : IsUpperSet S := by
    rintro a a' hle ⟨c, hc⟩
    rcases hb : ofLex (f a') with b | c'
    · exfalso
      have := f.monotone hle
      rw [← toLex_ofLex (f a), ← toLex_ofLex (f a'), hc, hb] at this
      exact Lex.not_inr_le_inl this
    · exact ⟨c', hb⟩
  by_cases hne : S.Nonempty
  · obtain ⟨g⟩ := h S hS hne
    refine Or.inr ((Emb.of g).trans ?_)
    let f' : S ↪o β ⊕ₗ γ := (OrderEmbedding.subtype (· ∈ S)).trans f
    exact emb_of_forall_inr f' fun d => d.2
  · refine Or.inl (emb_of_forall_inl f fun a => ?_)
    rcases hb : ofLex (f a) with b | c
    · exact ⟨b, rfl⟩
    · exact absurd ⟨a, c, hb⟩ hne

theorem LeftIndec.indec (h : LeftIndec α) : Indec α :=
  indec_dual_iff.1 (RightIndec.indec (rightIndec_dual_iff.2 h))

end Indec

end LOEmb

