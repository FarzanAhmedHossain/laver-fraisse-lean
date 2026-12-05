import LOEmb.Laver.BQO.Ramsey
import LOEmb.Laver.BQO.MinBad
import LOEmb.Laver.BQO.WTree

/-!
# Theorem W: well-founded labelled trees are bqo

Blueprint §3, A6 (`LOEmb/Laver/BQO/Trees.lean`).

`WTree.bqo`: if the leaf labels and node tags form a bqo (`L ⊕ T`), then the well-founded
trees `WTree L T` are bqo under `≤_m`. This replaces Laver 1971, §2 (Theorem 2.2, the
generalization of Nash-Williams' infinite tree theorem to `Q`-trees), which Laver only applies
to well-founded trees (the codes `T(Φ)` of §4). The proof is minimal bad array
(`exists_minimal_bad`, ranking = proper subtree) plus clopen Ramsey.

As a corollary we get Higman's lemma for bqo (`bqo_list`, cf. Laver 1971 Thm 1.1 / Nash-Williams),
by encoding lists as unary trees (`listCode`).
-/

universe u v w

namespace Laver

namespace TreesAux

variable {L : Type v} {T : Type w}

/-- The root label of a tree, in `L ⊕ T`. -/
def rootLab : WTree.{u} L T → L ⊕ T
  | .leaf a => .inl a
  | .node t _ _ => .inr t

open Classical in
/-- A child of `x` witnessing that `x` does not embed into `y` (if there is one). -/
noncomputable def pick [Preorder L] [Preorder T] :
    WTree.{u} L T → WTree.{u} L T → WTree.{u} L T
  | .node t I f, .node _ _ g =>
    if h : ∃ i, ∀ j, ¬ f i ≤ g j then f h.choose else .node t I f
  | x, _ => x

theorem pick_spec [Preorder L] [Preorder T] {x y : WTree.{u} L T}
    (hρ : rootLab x ≤ rootLab y) (hxy : ¬ x ≤ y) :
    WTree.Child (pick x y) x ∧ ∀ z, WTree.Child z y → ¬ pick x y ≤ z := by
  cases x with
  | leaf a =>
    cases y with
    | leaf b =>
      exact absurd (WTree.Le.leaf (Sum.inl_le_inl_iff.mp hρ)) hxy
    | node t' J g => exact absurd hρ (by simp [rootLab])
  | node t I f =>
    cases y with
    | leaf b => exact absurd hρ (by simp [rootLab])
    | node t' J g =>
      have ht : t ≤ t' := Sum.inr_le_inr_iff.mp hρ
      have hex : ∃ i, ∀ j, ¬ f i ≤ g j := by
        by_contra hne
        push Not at hne
        choose φ hφ using hne
        exact hxy (WTree.node_le_node_iff.mpr (.inl ⟨ht, φ, hφ⟩))
      have hp : pick (.node t I f) (.node t' J g) = f hex.choose := by
        simp only [pick, hex, ↓reduceDIte]
      rw [hp]
      refine ⟨.mk _, fun z hz => ?_⟩
      cases hz with
      | mk j => exact hex.choose_spec j

end TreesAux

open TreesAux in
/-- Theorem W (replaces Laver 1971, Thm 2.2, for well-founded trees). -/
theorem WTree.bqo {L : Type v} {T : Type w} [Preorder L] [Preorder T] (h : BQO (L ⊕ T)) :
    BQO (WTree.{u} L T) := by
  classical
  by_contra hne
  obtain ⟨f, hf, hbad⟩ := not_isBQO_iff.mp hne
  have hR : PartialRanking (α := WTree.{u} L T) (· ≤ ·) WTree.Sub :=
    ⟨fun a => le_refl a, WTree.sub_wf, fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2,
      fun _ _ _ h1 h2 => WTree.le_trans_sub h1 h2, fun _ _ h => WTree.le_of_sub h⟩
  obtain ⟨g, hg, hgbad, hmin⟩ := exists_minimal_bad hR f hf hbad
  obtain ⟨w, b, hb⟩ := clopen_ramsey
    (fun X => decide (rootLab (g X) ≤ rootLab (g (shift X))))
    ((hg.prod hg.shift).comp
      (fun p : WTree.{u} L T × WTree.{u} L T => decide (rootLab p.1 ≤ rootLab p.2)))
  cases b with
  | false =>
    obtain ⟨X, hX⟩ := h (fun X => rootLab (g (X.trans w))) ((hg.restrict w).comp rootLab)
    have := hb X
    rw [shift_trans] at this
    exact absurd hX (of_decide_eq_false this)
  | true =>
    have hρ : ∀ X : InfSeq, rootLab (g (X.trans w)) ≤ rootLab (g ((shift X).trans w)) := by
      intro X
      have := of_decide_eq_true (hb X)
      rwa [shift_trans] at this
    have hspec : ∀ X : InfSeq, WTree.Child (pick (g (X.trans w)) (g ((shift X).trans w)))
        (g (X.trans w)) ∧ ∀ z, WTree.Child z (g ((shift X).trans w)) →
          ¬ pick (g (X.trans w)) (g ((shift X).trans w)) ≤ z := by
      intro X
      refine pick_spec (hρ X) ?_
      have := hgbad (X.trans w)
      rwa [shift_trans] at this
    refine hmin w (fun X => pick (g (X.trans w)) (g ((shift X).trans w))) ?_
      (fun X => Relation.TransGen.single (hspec X).1) ?_
    · have := ((hg.restrict w).prod (hg.restrict w).shift).comp
        (fun p : WTree.{u} L T × WTree.{u} L T => pick p.1 p.2)
      exact this
    · intro X hX
      exact (hspec X).2 _ (hspec (shift X)).1 hX

/-- Lists as unary trees: the empty list is a leaf, `a :: l` is a node tagged `a` with a
single child. -/
def listCode {α : Type v} : List α → WTree.{0} PUnit.{1} α
  | [] => .leaf ⟨⟩
  | a :: l => .node a PUnit (fun _ => listCode l)

theorem listCode_reflect {α : Type v} [Preorder α] {l l' : List α} :
    listCode l ≤ listCode l' → List.SublistForall₂ (· ≤ ·) l l' := by
  induction l' generalizing l with
  | nil =>
    intro h
    cases l with
    | nil => exact .nil
    | cons a l => exact absurd h WTree.not_node_le_leaf
  | cons a' l' ih =>
    intro h
    cases l with
    | nil => exact .nil
    | cons a l =>
      rcases WTree.node_le_node_iff.mp h with ⟨ha, φ, hφ⟩ | ⟨j, hj⟩
      · exact .cons ha (ih (hφ ⟨⟩))
      · exact .cons_right (ih hj)

/-- A9: Higman's lemma for bqo. -/
theorem bqo_list {α : Type v} [Preorder α] (h : BQO α) :
    IsBQO (List.SublistForall₂ (α := α) (· ≤ ·)) :=
  (WTree.bqo (BQO.sum (isBQO_of_finite _) h)).of_reflect listCode
    (fun _ _ => listCode_reflect)

end Laver
