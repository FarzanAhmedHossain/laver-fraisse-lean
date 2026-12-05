import LOEmb.Laver.Order.Galvin
import LOEmb.Laver.Order.QLO

/-!
# The hierarchy `HCls α β` (replaces Laver's `𝔇_{αβ}` and 3.5(ii))

Blueprint §6, D1 (`LOEmb/Laver/Main/HClass.lean`).

Laver 1971 works (Thm 4.7, Case 3, and 3.5(ii)) with a hierarchy `𝔇_{αβ}` built from Galvin's
types `η_{γδ}`. We never construct `η_{γδ}`. Instead:

* `Shuf γ δ S` says that `S` is in `Cls γ δ` (Laver Cor. 3.4's class
  `{φ σ-scattered : γ* ≰ φ, δ ≰ φ}`) with `γ, δ` regular uncountable; it is the index type of a
  "shuffle" sum.
* `HCls α β` is the inductive class generated from orders with at most one point by
  isomorphism, sums over ordinals `< β`, reverse sums over ordinals `< α`, and sums indexed by
  `Shuf γ δ` orders for pairs `(γ,δ)` strictly below `(α,β)` componentwise.
* `exists_shuf_of_not_rich` is the dichotomy replacing Laver's "every interval of `|L|` is in
  `𝔇_{αβ}` or `≡ η_{αβ}`" (proof of Thm 4.5): a dense `Cls α β` order that is not `Rich α β`
  has an open interval in `Shuf γ δ` for a strictly smaller pair `(γ,δ)`.
-/

universe u v w

namespace Laver

open LOEmb Cardinal Ordinal Order

/-- Index orders of shuffle sums: `Cls γ δ` with `γ, δ` regular uncountable.
(Review: `Rich` and `Nontrivial` are not required.) -/
def Shuf (γ δ : Cardinal.{u}) (S : Type u) [LinearOrder S] : Prop :=
  ℵ₀ < γ ∧ ℵ₀ < δ ∧ γ.IsRegular ∧ δ.IsRegular ∧ Cls γ δ S

/-- The hierarchy replacing Laver's `𝔇_{αβ}` (Laver 3.5(ii), Thm 4.7 Case 3). -/
inductive HCls (α β : Cardinal.{u}) : LinOrd.{u} → Prop
  | sub (S : LinOrd.{u}) : Subsingleton S → HCls α β S
  | iso {S S' : LinOrd.{u}} : (S ≃o S') → HCls α β S → HCls α β S'
  | wsum (o : Ordinal.{u}) (ho : o < β.ord) (A : o.ToType → LinOrd.{u}) :
      (∀ x, HCls α β (A x)) → HCls α β (LinOrd.of (Σₗ x, A x))
  | rsum (o : Ordinal.{u}) (ho : o < α.ord) (A : (o.ToType)ᵒᵈ → LinOrd.{u}) :
      (∀ x, HCls α β (A x)) → HCls α β (LinOrd.of (Σₗ x, A x))
  | shuf (γ δ : Cardinal.{u}) (hγ : γ ≤ α) (hδ : δ ≤ β) (hne : γ ≠ α ∨ δ ≠ β)
      (S : LinOrd.{u}) (hS : Shuf γ δ S) (A : S → LinOrd.{u}) :
      (∀ x, HCls α β (A x)) → HCls α β (LinOrd.of (Σₗ x, A x))

variable {α β γ δ : Cardinal.{u}}

/-- Associativity of lexicographic sums. -/
private noncomputable def assocIso {I : Type u} [LinearOrder I] (B : I → Type u)
    [∀ i, LinearOrder (B i)] (C : (Σₗ i, B i) → Type u) [∀ z, LinearOrder (C z)] :
    (Σₗ z, C z) ≃o Σₗ i, Σₗ b : B i, C (toLex ⟨i, b⟩) :=
  StrictMono.orderIsoOfSurjective
    (fun x => toLex ⟨(ofLex (ofLex x).1).1, toLex ⟨(ofLex (ofLex x).1).2, (ofLex x).2⟩⟩)
    (by
      rintro ⟨⟨i, j⟩, a⟩ ⟨⟨i', j'⟩, b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Sigma.Lex.left _ _ h
        · exact Sigma.Lex.right _ _ (Sigma.Lex.left _ _ h)
      · exact Sigma.Lex.right _ _ (Sigma.Lex.right _ _ h))
    (by
      rintro ⟨i, ⟨j, a⟩⟩
      exact ⟨toLex ⟨toLex ⟨i, j⟩, a⟩, rfl⟩)

/-- Reindexing a lexicographic sum along an order isomorphism. -/
private noncomputable def reindexIso {I J : Type u} [LinearOrder I] [LinearOrder J] (e : I ≃o J)
    (A : J → Type u) [∀ j, LinearOrder (A j)] : (Σₗ i, A (e i)) ≃o Σₗ j, A j :=
  StrictMono.orderIsoOfSurjective (fun x => toLex ⟨e (ofLex x).1, (ofLex x).2⟩)
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
      · exact Sigma.Lex.left _ _ (e.strictMono h)
      · exact Sigma.Lex.right _ _ h)
    (by
      rintro ⟨j, b⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨toLex ⟨i, b⟩, rfl⟩)

/-- A sum over a subsingleton index with a chosen point. -/
private noncomputable def subsingletonIso {I : Type u} [LinearOrder I] [Subsingleton I] (s : I)
    (A : I → Type u) [∀ i, LinearOrder (A i)] : A s ≃o Σₗ i, A i :=
  StrictMono.orderIsoOfSurjective (fun a => toLex ⟨s, a⟩)
    (fun a b h => Sigma.Lex.right _ _ h)
    (by
      rintro ⟨t, b⟩
      obtain rfl := Subsingleton.elim t s
      exact ⟨b, rfl⟩)

theorem HCls.ofIso {X Y : Type u} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y)
    (h : HCls α β (LinOrd.of X)) : HCls α β (LinOrd.of Y) :=
  HCls.iso (S := LinOrd.of X) (S' := LinOrd.of Y) e h

/-- `HCls α β` is closed under `HCls α β`-indexed sums. -/
theorem HCls.sigma {S : LinOrd.{u}} (hS : HCls α β S) (A : S → LinOrd.{u})
    (hA : ∀ x, HCls α β (A x)) : HCls α β (LinOrd.of (Σₗ x, A x)) := by
  induction hS with
  | sub S hS =>
    rcases isEmpty_or_nonempty S with hE | ⟨⟨s⟩⟩
    · exact HCls.sub _ ⟨fun a _ => isEmptyElim (ofLex (show Σₗ x, A x from a)).1⟩
    · exact HCls.iso (S := A s) (S' := LinOrd.of (Σₗ x, A x))
        (subsingletonIso s (fun x => A x)) (hA s)
  | @iso S S' e _ ih =>
    exact HCls.ofIso (reindexIso e (fun x => A x)) (ih (fun x => A (e x)) (fun x => hA _))
  | wsum o ho B _ ih =>
    exact HCls.ofIso (assocIso (fun x => B x) (fun z => A z)).symm
      (HCls.wsum o ho (fun x => LinOrd.of (Σₗ b : B x, A (toLex ⟨x, b⟩)))
        (fun x => ih x _ (fun _ => hA _)))
  | rsum o ho B _ ih =>
    exact HCls.ofIso (assocIso (fun x => B x) (fun z => A z)).symm
      (HCls.rsum o ho (fun x => LinOrd.of (Σₗ b : B x, A (toLex ⟨x, b⟩)))
        (fun x => ih x _ (fun _ => hA _)))
  | shuf γ δ hγ hδ hne S hS' B _ ih =>
    exact HCls.ofIso (assocIso (fun x => B x) (fun z => A z)).symm
      (HCls.shuf γ δ hγ hδ hne S hS' (fun x => LinOrd.of (Σₗ b : B x, A (toLex ⟨x, b⟩)))
        (fun x => ih x _ (fun _ => hA _)))

/-- Well-ordered sums of length not embedding `β` stay in `HCls α β`. -/
theorem HCls.wellOrder (W : Type u) [LinearOrder W] [WellFoundedLT W]
    (hW : ¬ Emb β.ord.ToType W) (A : W → LinOrd.{u}) (hA : ∀ x, HCls α β (A x)) :
    HCls α β (LinOrd.of (Σₗ x, A x)) := by
  obtain ⟨e⟩ := wellOrder_iso_toType W
  have ho : typeLT W < β.ord := typeLT_lt_of_not_emb W hW
  have h := HCls.wsum (α := α) (typeLT W) ho (fun x => A (e.symm x)) (fun x => hA _)
  exact HCls.ofIso ((reindexIso e.symm (fun x => A x))) h

-- DEVIATION: binders elided in the blueprint (`...`) are spelled out as in `HCls.wellOrder`.
/-- Reverse-well-ordered sums of length not embedding `α*` stay in `HCls α β`. -/
theorem HCls.revWellOrder (W : Type u) [LinearOrder W] [WellFoundedGT W]
    (hW : ¬ Emb (α.ord.ToType)ᵒᵈ W) (A : W → LinOrd.{u}) (hA : ∀ x, HCls α β (A x)) :
    HCls α β (LinOrd.of (Σₗ x, A x)) := by
  obtain ⟨e⟩ := wellOrder_iso_toType Wᵒᵈ
  have hW' : ¬ Emb α.ord.ToType Wᵒᵈ := fun h => hW (emb_dual_right.1 h)
  have ho : typeLT Wᵒᵈ < α.ord := typeLT_lt_of_not_emb Wᵒᵈ hW'
  let e' : W ≃o ((typeLT Wᵒᵈ).ToType)ᵒᵈ := e.dual
  have h := HCls.rsum (β := β) (typeLT Wᵒᵈ) ho (fun x => A (e'.symm x)) (fun x => hA _)
  exact HCls.ofIso ((reindexIso e'.symm (fun x => A x))) h

-- DEVIATION: the blueprint leaves `(hA)` untyped; it is `∀ x, HCls α β (A x)`.
/-- Sums of two members of `HCls α β`. -/
theorem HCls.fin2 (hβ : ℵ₀ ≤ β) (A : ULift.{u} (Fin 2) → LinOrd.{u})
    (hA : ∀ x, HCls α β (A x)) : HCls α β (LinOrd.of (Σₗ x, A x)) := by
  refine HCls.wellOrder _ ?_ A hA
  exact (not_emb_ord_of_mk_lt _ ((lt_aleph0_of_finite _).trans_le hβ)).1

theorem Shuf.of_emb {S S' : Type u} [LinearOrder S] [LinearOrder S'] (h : Shuf γ δ S)
    (e : Emb S' S) : Shuf γ δ S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Cls.of_emb e h.2.2.2.2⟩

/-- The dichotomy replacing "every interval is in `𝔇_{αβ}` or `≡ η_{αβ}`" (Laver Thm 4.5). -/
theorem exists_shuf_of_not_rich (hα : α.IsRegular) (hβ : β.IsRegular) (hα₀ : ℵ₀ < α)
    (hβ₀ : ℵ₀ < β) (J : Type u) [LinearOrder J] [DenselyOrdered J] (hJ : Cls α β J)
    (hnr : ¬ Rich α β J) :
    ∃ x y : J, x < y ∧ ∃ γ δ : Cardinal.{u}, γ ≤ α ∧ δ ≤ β ∧ (γ ≠ α ∨ δ ≠ β) ∧
      Shuf γ δ (Set.Ioo x y) := by
  have hrich := mt (rich_of_regular (S := J) hα₀.le hβ₀.le) hnr
  push Not at hrich
  obtain ⟨x, y, hxy, hc⟩ := hrich
  have hsub : Emb (Set.Ioo x y) J := Emb.ofStrictMono Subtype.val (fun _ _ h => h)
  have hσ : SigmaScattered (Set.Ioo x y) := hJ.1.subset _
  have : Nonempty (Set.Ioo x y) := let ⟨z, hz⟩ := exists_between hxy; ⟨⟨z, hz⟩⟩
  have : NoMaxOrder (Set.Ioo x y) := ⟨fun a => by
    obtain ⟨b, hb1, hb2⟩ := exists_between a.2.2
    exact ⟨⟨b, a.2.1.trans hb1, hb2⟩, hb1⟩⟩
  have : NoMinOrder (Set.Ioo x y) := ⟨fun a => by
    obtain ⟨b, hb1, hb2⟩ := exists_between a.2.1
    exact ⟨⟨b, hb1, hb2.trans a.2.2⟩, hb2⟩⟩
  have hω : Emb (ℵ₀ : Cardinal.{u}).ord.ToType (ULift.{u} ℕ) := by
    have h := (not_emb_iff_typeLT_lt (ULift.{u} ℕ) (o := (ℵ₀ : Cardinal.{u}).ord)).not
    rw [not_not] at h
    refine h.2 ?_
    rw [Cardinal.ord_aleph0, Ordinal.type_lt_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
    exact lt_irrefl _
  have hup : Emb (ℵ₀ : Cardinal.{u}).ord.ToType (Set.Ioo x y) := by
    obtain ⟨f, hf⟩ := Nat.exists_strictMono (Set.Ioo x y)
    exact hω.trans (Emb.ofStrictMono (fun n => f n.down) (fun a b h => hf h))
  have hdown : Emb ((ℵ₀ : Cardinal.{u}).ord.ToType)ᵒᵈ (Set.Ioo x y) := by
    obtain ⟨f, hf⟩ := Nat.exists_strictAnti (Set.Ioo x y)
    exact hω.dual.trans (Emb.ofStrictMono (fun n => f (OrderDual.ofDual n).down)
      (fun a b h => hf h))
  rcases (imp_iff_not_or.1 hc).imp_left (by push Not; exact id) with
    ⟨κ, hκ, hκα, hne⟩ | ⟨κ, hκ, hκβ, hne⟩
  · have hκ₀ : ℵ₀ < κ := by
      refine lt_of_le_of_ne hκ.aleph0_le ?_
      rintro rfl
      exact hne hdown
    refine ⟨x, y, hxy, κ, β, hκα.le, le_rfl, Or.inl hκα.ne, hκ₀, hβ₀, hκ, hβ, hσ, hne, ?_⟩
    exact fun h => hJ.2.2 (h.trans hsub)
  · have hκ₀ : ℵ₀ < κ := by
      refine lt_of_le_of_ne hκ.aleph0_le ?_
      rintro rfl
      exact hne hup
    refine ⟨x, y, hxy, α, κ, le_rfl, hκβ.le, Or.inr hκβ.ne, hα₀, hκ₀, hα, hκ, hσ, ?_, hne⟩
    exact fun h => hJ.2.1 (h.trans hsub)

end Laver
