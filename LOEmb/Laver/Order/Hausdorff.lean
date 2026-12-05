import LOEmb.Laver.Order.Condense
import LOEmb.Laver.Order.Scattered

/-!
# Hausdorff's theorem

Blueprint §4, B5 (`LOEmb/Laver/Order/Hausdorff.lean`); Laver 1971, 3.1.

`HS` is the class of linear orders generated from orders with at most one point by
isomorphism, well-ordered sums and reverse-well-ordered sums (Hausdorff's hierarchy of
scattered types). Hausdorff's theorem: every scattered linear order lies in `HS`.

Proof plan: apply `Condense` with `Good K := HS (LinOrd.of K)`. If there are at least two
classes, the class order is dense and nontrivial, so `ℚ` embeds into it and hence into `L`;
otherwise `good_univ_of_subsingleton`. The converse (`HS ⇒ scattered`) is not needed.
-/

universe u v w

namespace Laver

open LOEmb

/-- Hausdorff's hierarchy of scattered orders (Laver 3.1). -/
inductive HS : LinOrd.{u} → Prop
  | sub (S : LinOrd.{u}) : Subsingleton S → HS S
  | iso {S S' : LinOrd.{u}} : (S ≃o S') → HS S → HS S'
  | wsum (W : Type u) [LinearOrder W] [WellFoundedLT W] (A : W → LinOrd.{u}) :
      (∀ w, HS (A w)) → HS (LinOrd.of (Σₗ w, A w))
  | rsum (W : Type u) [LinearOrder W] [WellFoundedGT W] (A : W → LinOrd.{u}) :
      (∀ w, HS (A w)) → HS (LinOrd.of (Σₗ w, A w))

/-- A union of blocks ordered along `W` is isomorphic to the lexicographic sum of the blocks. -/
private noncomputable def sigmaIsoUnion {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    (P : W → Set L) (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    (Σₗ w, P w) ≃o (⋃ w, P w : Set L) :=
  StrictMono.orderIsoOfSurjective
    (fun a : Σₗ w, P w => (⟨(ofLex a).2.1, Set.mem_iUnion_of_mem (ofLex a).1 (ofLex a).2.2⟩ :
      (⋃ w, P w : Set L)))
    (by
      intro a b hab
      rcases a with ⟨i, x⟩
      rcases b with ⟨j, y⟩
      rcases (Sigma.Lex.lt_def).1 hab with h | ⟨h, h'⟩
      · exact hlt i j h x.1 x.2 y.1 y.2
      · dsimp only at h
        subst h
        exact h')
    (by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      exact ⟨toLex ⟨w, ⟨x, hw⟩⟩, rfl⟩)

private theorem hs_iUnion_w {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    [WellFoundedLT W] (P : W → Set L) (hg : ∀ w, HS (LinOrd.of (P w)))
    (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    HS (LinOrd.of (⋃ w, P w : Set L)) :=
  HS.iso (S := LinOrd.of (Σₗ w, LinOrd.of (P w))) (sigmaIsoUnion W P hlt)
    (HS.wsum W (fun w => LinOrd.of (P w)) hg)

private theorem hs_iUnion_r {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    [WellFoundedGT W] (P : W → Set L) (hg : ∀ w, HS (LinOrd.of (P w)))
    (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    HS (LinOrd.of (⋃ w, P w : Set L)) :=
  HS.iso (S := LinOrd.of (Σₗ w, LinOrd.of (P w))) (sigmaIsoUnion W P hlt)
    (HS.rsum W (fun w => LinOrd.of (P w)) hg)

private theorem hs_goodSys (L : Type u) [LinearOrder L] :
    GoodSys (fun K : Set L => HS (LinOrd.of K)) where
  empty := HS.sub _ (by
    show Subsingleton (∅ : Set L)
    infer_instance)
  single x := HS.sub _ (by
    show Subsingleton ({x} : Set L)
    infer_instance)
  union K₁ K₂ h₁ h₂ hlt := by
    let P : ULift.{u} Bool → Set L := fun b => if b.down then K₂ else K₁
    have hU : K₁ ∪ K₂ = ⋃ b, P b := by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, P]
      constructor
      · rintro (hz | hz)
        · exact ⟨⟨false⟩, by simpa using hz⟩
        · exact ⟨⟨true⟩, by simpa using hz⟩
      · rintro ⟨⟨b⟩, hb⟩
        cases b
        · exact Or.inl (by simpa using hb)
        · exact Or.inr (by simpa using hb)
    rw [hU]
    have : WellFoundedLT (ULift.{u} Bool) := Finite.to_wellFoundedLT
    refine hs_iUnion_w _ P (fun ⟨b⟩ => ?_) ?_
    · cases b
      · simpa [P] using h₁
      · simpa [P] using h₂
    · rintro ⟨b⟩ ⟨b'⟩ hbb' x hx y hy
      have hb : b < b' := hbb'
      cases b <;> cases b'
      · exact absurd hb (lt_irrefl _)
      · simp only [P] at hx hy
        exact hlt x (by simpa using hx) y (by simpa using hy)
      · exact absurd hb (by decide)
      · exact absurd hb (lt_irrefl _)
  wsum W _ _ P _ hg hlt := hs_iUnion_w W P hg hlt
  rsum W _ _ P _ hg hlt := hs_iUnion_r W P hg hlt

-- DEVIATION: the optional eliminator `HS.induction_on_type` is not stated (blueprint: optional).
/-- Hausdorff's theorem (Laver 3.1): every scattered linear order is in `HS`. -/
theorem hausdorff (L : Type u) [LinearOrder L] (h : Scattered L) : HS (LinOrd.of L) := by
  have hG := hs_goodSys L
  rcases subsingleton_or_nontrivial (Classes _ hG) with hs | hn
  · have := good_univ_of_subsingleton _ hG hs
    exact HS.iso (S := LinOrd.of (Set.univ : Set L)) (OrderIso.Set.univ (α := L)) this
  · exfalso
    obtain ⟨f⟩ := emb_classes _ hG
    exact h ⟨(Order.embedding_from_countable_to_dense ℚ (Classes _ hG)).some.trans f⟩

end Laver
