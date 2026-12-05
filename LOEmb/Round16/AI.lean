import LOEmb.Laver.Main.Theorem
import LOEmb.Round14.SigmaCondense
import LOEmb.NSA
import LOEmb.Absorb
import LOEmb.Sums

/-!
# Round 16, part 1: additive indecomposability (report §22.2, terminology and `lem:prelim:SI`)

Labelled (`QLO`) and unlabelled forms of additive indecomposability:

* `CutAI Φ` : for every cut (lower set) `D` of `Φ`, `Φ ≤ Φ|D` or `Φ ≤ Φ|Dᶜ`
  (the cut form `lem:prelim:SI`(a); no nonemptiness is built in);
* `RightAI` / `LeftAI` : `Φ` embeds (labelled) in each nonempty final / initial segment;
* `CutIndec X` : the unlabelled cut form; `cutIndec_iff_forall_emb_sum` shows that it is exactly
  the paper's `def:prelim:indec` condition with `B, C` ranging over `Type u`, and
  `CutIndec.emb_sum` gives the condition for `B, C` in any universe;
  for `X : Type`, `cutIndec_iff_indec` relates it to the project's `LOEmb.Indec`.

Also: `≡`-invariance (`CutAI.of_lequiv`), `lem:prelim:SI`(b) for list sums
(`CutAI.exists_mem_le_of_le_lsum`), `lem:prelim:SI`(c) (`RightAI.cutAI`, `LeftAI.cutAI`), and
dropping empty summands of a list sum (`exists_lsum_nonempty`).
-/

universe u v w

namespace LOEmb.Round16

open Laver Laver.QLO LOEmb

/-! ## Labelled forms -/

section Labelled

variable {Q : Type v} [Preorder Q]

/-- Cut form of additive indecomposability for labelled orders. -/
def CutAI (Φ : QLO.{u} Q) : Prop :=
  ∀ D : Set Φ.carrier, IsLowerSet D → Φ ≤ Φ.restrict D ∨ Φ ≤ Φ.restrict Dᶜ

/-- Labelled right-indecomposability: `Φ` embeds in each nonempty final segment. -/
def RightAI (Φ : QLO.{u} Q) : Prop :=
  ∀ F : Set Φ.carrier, IsUpperSet F → F.Nonempty → Φ ≤ Φ.restrict F

/-- Labelled left-indecomposability: `Φ` embeds in each nonempty initial segment. -/
def LeftAI (Φ : QLO.{u} Q) : Prop :=
  ∀ J : Set Φ.carrier, IsLowerSet J → J.Nonempty → Φ ≤ Φ.restrict J

theorem restrict_le_restrict (Φ : QLO.{u} Q) {K K' : Set Φ.carrier} (h : K ⊆ K') :
    Φ.restrict K ≤ Φ.restrict K' :=
  ⟨OrderEmbedding.ofStrictMono (α := K) (β := K') (fun x => ⟨x.1, h x.2⟩)
    (fun _ _ hab => hab), fun _ => le_rfl⟩

theorem le_restrict_univ (Φ : QLO.{u} Q) : Φ ≤ Φ.restrict Set.univ :=
  ⟨OrderEmbedding.ofStrictMono (α := Φ.carrier) (β := (Set.univ : Set Φ.carrier))
    (fun x => ⟨x, Set.mem_univ _⟩) (fun _ _ hab => hab), fun _ => le_rfl⟩

theorem restrict_le (Φ : QLO.{u} Q) (K : Set Φ.carrier) : Φ.restrict K ≤ Φ :=
  ⟨OrderEmbedding.subtype _, fun _ => le_rfl⟩

/-- An empty labelled order embeds in everything. -/
theorem le_of_isEmpty {Φ : QLO.{u} Q} (h : IsEmpty Φ.carrier) (Ψ : QLO.{u} Q) : Φ ≤ Ψ :=
  ⟨OrderEmbedding.ofStrictMono (fun x => isEmptyElim x) (fun x => isEmptyElim x),
    fun x => isEmptyElim x⟩

theorem isEmpty_of_le {Φ Ψ : QLO.{u} Q} (h : Φ ≤ Ψ) (hΨ : IsEmpty Ψ.carrier) :
    IsEmpty Φ.carrier := by
  obtain ⟨f, -⟩ := h
  exact ⟨fun x => hΨ.false (f x)⟩

theorem nonempty_of_le {Φ Ψ : QLO.{u} Q} (h : Φ ≤ Ψ) (hΦ : Nonempty Φ.carrier) :
    Nonempty Ψ.carrier := by
  obtain ⟨f, -⟩ := h
  exact ⟨f hΦ.some⟩

/-- Preimages of cuts along a labelled embedding. -/
theorem restrict_preimage_le {Φ Ψ : QLO.{u} Q} (f : Φ.carrier ↪o Ψ.carrier)
    (hf : ∀ x, Φ.lab x ≤ Ψ.lab (f x)) (K : Set Ψ.carrier) :
    Φ.restrict (f ⁻¹' K) ≤ Ψ.restrict K :=
  ⟨OrderEmbedding.ofStrictMono (α := (f ⁻¹' K : Set Φ.carrier)) (β := K)
    (fun x => ⟨f x.1, x.2⟩) (fun _ _ hab => f.strictMono hab), fun x => hf x.1⟩

theorem cutAI_of_isEmpty {Φ : QLO.{u} Q} (h : IsEmpty Φ.carrier) : CutAI Φ :=
  fun _ _ => Or.inl (le_of_isEmpty h _)

/-- `≡`-invariance of `CutAI` (only `Φ' ≤ Φ` and `Φ ≤ Φ'` are used). -/
theorem CutAI.of_le_le {Φ Φ' : QLO.{u} Q} (hΦ : CutAI Φ) (h₁ : Φ' ≤ Φ) (h₂ : Φ ≤ Φ') :
    CutAI Φ' := by
  intro D hD
  obtain ⟨f, hf⟩ := h₂
  rcases hΦ (f ⁻¹' D) (hD.preimage f.monotone) with h | h
  · exact Or.inl (h₁.trans (h.trans (restrict_preimage_le f hf D)))
  · exact Or.inr (h₁.trans (h.trans (restrict_preimage_le f hf Dᶜ)))

theorem CutAI.of_lequiv {Φ Φ' : QLO.{u} Q} (hΦ : CutAI Φ) (h : LEquiv Φ Φ') : CutAI Φ' :=
  hΦ.of_le_le h.2 h.1

/-- `lem:prelim:SI`(c), right form. -/
theorem RightAI.cutAI {Φ : QLO.{u} Q} (h : RightAI Φ) : CutAI Φ := by
  intro D hD
  by_cases hne : (Dᶜ).Nonempty
  · exact Or.inr (h _ hD.compl hne)
  · left
    have hDu : Set.univ ⊆ D := by
      intro x _
      by_contra hx
      exact hne ⟨x, hx⟩
    exact (le_restrict_univ Φ).trans (restrict_le_restrict Φ hDu)

/-- `lem:prelim:SI`(c), left form. -/
theorem LeftAI.cutAI {Φ : QLO.{u} Q} (h : LeftAI Φ) : CutAI Φ := by
  intro D hD
  by_cases hne : D.Nonempty
  · exact Or.inl (h _ hD hne)
  · right
    have hDu : Set.univ ⊆ Dᶜ := by
      intro x _ hx
      exact hne ⟨x, hx⟩
    exact (le_restrict_univ Φ).trans (restrict_le_restrict Φ hDu)

theorem cutAI_pt (q : Q) : CutAI (pt.{u} q) := by
  intro D _
  by_cases h : (PUnit.unit : PUnit.{u+1}) ∈ D
  · left
    exact ⟨OrderEmbedding.ofStrictMono (α := PUnit.{u+1}) (β := D) (fun _ => ⟨_, h⟩)
      (fun a b hab => absurd hab (by simp)), fun _ => le_rfl⟩
  · right
    exact ⟨OrderEmbedding.ofStrictMono (α := PUnit.{u+1}) (β := (Dᶜ : Set PUnit.{u+1}))
      (fun _ => ⟨_, h⟩) (fun a b hab => absurd hab (by simp)), fun _ => le_rfl⟩

/-- The `inl`-part of a labelled embedding into `A + B` embeds into `A`. -/
private theorem restrict_inl_le {Φ A B : QLO.{u} Q} (f : Φ.carrier ↪o A.carrier ⊕ₗ B.carrier)
    (hf : ∀ x, Φ.lab x ≤ Sum.elim A.lab B.lab (ofLex (f x))) :
    Φ.restrict {x | ∃ a, ofLex (f x) = Sum.inl a} ≤ A := by
  let D : Set Φ.carrier := {x | ∃ a, ofLex (f x) = Sum.inl a}
  let g : D → A.carrier := fun x => Classical.choose x.2
  have hg : ∀ x : D, ofLex (f x.1) = Sum.inl (g x) := fun x => Classical.choose_spec x.2
  refine ⟨OrderEmbedding.ofStrictMono (α := D) g (fun (x y : D) hxy => ?_), fun (x : D) => ?_⟩
  · have := f.strictMono (show x.1 < y.1 from hxy)
    rw [← toLex_ofLex (f x.1), ← toLex_ofLex (f y.1), hg, hg] at this
    exact Sum.Lex.inl_lt_inl_iff.1 this
  · have h := hf x.1
    rw [hg] at h
    exact h

private theorem restrict_inr_le {Φ A B : QLO.{u} Q} (f : Φ.carrier ↪o A.carrier ⊕ₗ B.carrier)
    (hf : ∀ x, Φ.lab x ≤ Sum.elim A.lab B.lab (ofLex (f x))) :
    Φ.restrict {x | ∃ a, ofLex (f x) = Sum.inl a}ᶜ ≤ B := by
  let D : Set Φ.carrier := {x | ∃ a, ofLex (f x) = Sum.inl a}
  have hex : ∀ x : (Dᶜ : Set Φ.carrier), ∃ b, ofLex (f x.1) = Sum.inr b := by
    intro x
    rcases h : ofLex (f x.1) with a | b
    · exact absurd ⟨a, h⟩ x.2
    · exact ⟨b, rfl⟩
  let g : (Dᶜ : Set Φ.carrier) → B.carrier := fun x => Classical.choose (hex x)
  have hg : ∀ x, ofLex (f x.1) = Sum.inr (g x) := fun x => Classical.choose_spec (hex x)
  refine ⟨OrderEmbedding.ofStrictMono (α := (Dᶜ : Set Φ.carrier)) g
    (fun (x y : (Dᶜ : Set Φ.carrier)) hxy => ?_), fun (x : (Dᶜ : Set Φ.carrier)) => ?_⟩
  · have := f.strictMono (show x.1 < y.1 from hxy)
    rw [← toLex_ofLex (f x.1), ← toLex_ofLex (f y.1), hg, hg] at this
    exact Sum.Lex.inr_lt_inr_iff.1 this
  · have h := hf x.1
    rw [hg] at h
    exact h

/-- `CutAI` gives the sum form of additive indecomposability for labelled orders. -/
theorem CutAI.le_add {Φ A B : QLO.{u} Q} (hΦ : CutAI Φ) (h : Φ ≤ add A B) : Φ ≤ A ∨ Φ ≤ B := by
  obtain ⟨f0, hf0⟩ := h
  let f : Φ.carrier ↪o A.carrier ⊕ₗ B.carrier := f0
  have hf : ∀ x, Φ.lab x ≤ Sum.elim A.lab B.lab (ofLex (f x)) := hf0
  have hD : IsLowerSet {x | ∃ a, ofLex (f x) = Sum.inl a} := by
    intro x y hyx ⟨a, ha⟩
    rcases hb : ofLex (f y) with b | b
    · exact ⟨b, hb⟩
    · exfalso
      have := f.monotone hyx
      rw [← toLex_ofLex (f x), ← toLex_ofLex (f y), ha, hb] at this
      exact Sum.Lex.not_inr_le_inl this
  rcases hΦ _ hD with h | h
  · exact Or.inl (h.trans (restrict_inl_le f hf))
  · exact Or.inr (h.trans (restrict_inr_le f hf))

/-- `lem:prelim:SI`(b) for list sums. -/
theorem CutAI.exists_mem_le_of_le_lsum {Φ : QLO.{u} Q} (hne : Nonempty Φ.carrier)
    (hΦ : CutAI Φ) : ∀ l : List (QLO.{u} Q), Φ ≤ lsum l → ∃ X ∈ l, Φ ≤ X
  | [], h => by
    obtain ⟨f, -⟩ := h
    exact PEmpty.elim (f hne.some)
  | A :: l, h => by
    rcases hΦ.le_add h with h' | h'
    · exact ⟨A, List.mem_cons_self .., h'⟩
    · obtain ⟨X, hX, hX'⟩ := hΦ.exists_mem_le_of_le_lsum hne l h'
      exact ⟨X, List.mem_cons_of_mem _ hX, hX'⟩

theorem le_lsum_of_mem {X : QLO.{u} Q} : ∀ {l : List (QLO.{u} Q)}, X ∈ l → X ≤ lsum l
  | A :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨inlEmb _ _, fun _ => le_rfl⟩
    · exact (le_lsum_of_mem h).trans ⟨inrEmb _ _, fun _ => le_rfl⟩

/-- Dropping empty summands of a list sum. -/
theorem exists_lsum_nonempty :
    ∀ l : List (QLO.{u} Q), ∃ l' : List (QLO.{u} Q), LEquiv (lsum l) (lsum l') ∧
      ∀ X ∈ l', X ∈ l ∧ Nonempty X.carrier
  | [] => ⟨[], LEquiv.refl _, fun _ h => absurd h List.not_mem_nil⟩
  | A :: l => by
    obtain ⟨l', h, hl'⟩ := exists_lsum_nonempty l
    by_cases hA : Nonempty A.carrier
    · refine ⟨A :: l', add_lequiv (LEquiv.refl A) h, fun X hX => ?_⟩
      rcases List.mem_cons.1 hX with rfl | hX
      · exact ⟨List.mem_cons_self .., hA⟩
      · exact ⟨List.mem_cons_of_mem _ (hl' X hX).1, (hl' X hX).2⟩
    · have hAe : IsEmpty A.carrier := not_nonempty_iff.1 hA
      refine ⟨l', ?_, fun X hX => ⟨List.mem_cons_of_mem _ (hl' X hX).1, (hl' X hX).2⟩⟩
      have e1 : add A (lsum l) ≤ lsum l :=
        (add_le_add (le_of_isEmpty hAe empty) le_rfl).trans (empty_add_liso _).le
      have e2 : lsum l ≤ add A (lsum l) := ⟨inrEmb _ _, fun _ => le_rfl⟩
      exact LEquiv.trans ⟨e1, e2⟩ h

end Labelled

/-! ## Unlabelled forms -/

section Unlabelled

variable {X : Type u} [LinearOrder X]

/-- Cut form of (additive) indecomposability for unlabelled orders (`lem:prelim:SI`(a)). -/
def CutIndec (X : Type u) [LinearOrder X] : Prop :=
  ∀ D : Set X, IsLowerSet D → Emb X D ∨ Emb X (Dᶜ : Set X)

/-- The cut form gives `X ≤ B + C → X ≤ B ∨ X ≤ C` for `B, C` in any universe. -/
theorem CutIndec.emb_sum (h : CutIndec X) {B C : Type v} [LinearOrder B] [LinearOrder C]
    (hf : Emb X (B ⊕ₗ C)) : Emb X B ∨ Emb X C := by
  obtain ⟨f⟩ := hf
  let D : Set X := {x | ∃ b, ofLex (f x) = Sum.inl b}
  have hD : IsLowerSet D := by
    intro x y hyx ⟨a, ha⟩
    rcases hb : ofLex (f y) with b | b
    · exact ⟨b, hb⟩
    · exfalso
      have := f.monotone hyx
      rw [← toLex_ofLex (f x), ← toLex_ofLex (f y), ha, hb] at this
      exact Sum.Lex.not_inr_le_inl this
  rcases h D hD with h' | h'
  · refine Or.inl (h'.trans (emb_of_forall_inl ((OrderEmbedding.subtype _).trans f) ?_))
    intro d
    exact d.2
  · refine Or.inr (h'.trans (emb_of_forall_inr ((OrderEmbedding.subtype _).trans f) ?_))
    intro d
    rcases hb : ofLex (f d.1) with b | c
    · exact absurd ⟨b, hb⟩ d.2
    · exact ⟨c, hb⟩

/-- `CutIndec` is exactly `def:prelim:indec` (without nonemptiness) with `B, C : Type u`. -/
theorem cutIndec_iff_forall_emb_sum : CutIndec X ↔
    ∀ (B C : Type u) [LinearOrder B] [LinearOrder C], Emb X (B ⊕ₗ C) → Emb X B ∨ Emb X C := by
  refine ⟨fun h B C _ _ hf => h.emb_sum hf, fun h D hD => ?_⟩
  exact h D (Dᶜ : Set X) (emb_split D hD)

/-- `CutIndec` implies the project's `Indec` (which quantifies over `B, C : Type`). -/
theorem CutIndec.indec (h : CutIndec X) : Indec X := fun _ _ _ _ hf => h.emb_sum hf

/-- For `X : Type`, `CutIndec` and the project's `Indec` agree. -/
theorem cutIndec_iff_indec {X : Type} [LinearOrder X] : CutIndec X ↔ Indec X :=
  ⟨CutIndec.indec, fun h D hD => h D (Dᶜ : Set X) (emb_split D hD)⟩

theorem CutIndec.of_equi {Y : Type w} [LinearOrder Y] (h : CutIndec X) (e : Equi X Y) :
    CutIndec Y := by
  intro D hD
  obtain ⟨f⟩ := e.1
  have hD' : IsLowerSet (f ⁻¹' D) := hD.preimage f.monotone
  have k : ∀ K : Set Y, Emb (f ⁻¹' K : Set X) K := fun K =>
    Emb.ofStrictMono (fun x => (⟨f x.1, x.2⟩ : K)) (fun _ _ hab => f.strictMono hab)
  rcases h _ hD' with h' | h'
  · exact Or.inl (e.2.trans (h'.trans (k D)))
  · exact Or.inr (e.2.trans (h'.trans (k Dᶜ)))

end Unlabelled

/-! ## Labelled versus unlabelled -/

section Transfer

variable {Q : Type v} [Preorder Q]

theorem RightAI.rightIndec {Φ : QLO.{u} Q} (h : RightAI Φ) : RightIndec Φ.carrier :=
  fun F hF hne => emb_of_le _ _ (h F hF hne)

theorem LeftAI.leftIndec {Φ : QLO.{u} Q} (h : LeftAI Φ) : LeftIndec Φ.carrier :=
  fun J hJ hne => emb_of_le _ _ (h J hJ hne)

/-- With labels in a type where all labels are comparable, `CutAI` is `CutIndec`. -/
theorem cutAI_iff_cutIndec {Φ : QLO.{u} Q} (hQ : ∀ a b : Q, a ≤ b) :
    CutAI Φ ↔ CutIndec Φ.carrier := by
  constructor
  · intro h D hD
    rcases h D hD with h' | h'
    · exact Or.inl (emb_of_le _ _ h')
    · exact Or.inr (emb_of_le _ _ h')
  · intro h D hD
    rcases h D hD with h' | h'
    · obtain ⟨f⟩ := h'
      exact Or.inl ⟨f, fun _ => hQ _ _⟩
    · obtain ⟨f⟩ := h'
      exact Or.inr ⟨f, fun _ => hQ _ _⟩

theorem cutIndec_of_cutAI {Φ : QLO.{u} Q} (h : CutAI Φ) : CutIndec Φ.carrier := by
  intro D hD
  rcases h D hD with h' | h'
  · exact Or.inl (emb_of_le _ _ h')
  · exact Or.inr (emb_of_le _ _ h')

end Transfer

end LOEmb.Round16
