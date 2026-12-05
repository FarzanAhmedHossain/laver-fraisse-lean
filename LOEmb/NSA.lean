import LOEmb.Basic

/-!
# Lemma 13.2 and NSA

* `emb_rat_of_sandwich` : if `F₀ F₁ : X → X` are strictly monotone and `F₀ z < q < F₁ z`
  for all `z`, then `ℚ` embeds in `X` (binary-tree in-order construction).
* `emb_rat_of_emb_sum_pt_sum` (Lemma 13.2) : `Emb (X ⊕ₗ Unit ⊕ₗ X) X → Emb ℚ X`.
* `not_emb_sum_pt_of_rightIndec` (NSA) : scattered + right-indecomposable ⇒ `X + 1 ≰ X`.
* `not_emb_pt_sum_of_leftIndec` (mirror) : scattered + left-indecomposable ⇒ `1 + X ≰ X`.

The binary tree is `List Bool`; a node `s = [s₁, …, sₖ]` is sent to
`F_{s₁} (… (F_{sₖ} q))`. Its in-order is realised by the dyadic value `v s ∈ (0,1)`;
the range of `v` is a countable dense subset of `ℚ` without endpoints, hence `≅ ℚ`
by Cantor's back-and-forth theorem (`Order.iso_of_countable_dense`).
-/

universe u

namespace LOEmb
namespace NSA

open Sum

/-- Dyadic value of a binary-tree node (in-order position). -/
def v : List Bool → ℚ
  | [] => 1 / 2
  | false :: s => v s / 2
  | true :: s => 1 / 2 + v s / 2

theorem v_pos_lt : ∀ s, 0 < v s ∧ v s < 1
  | [] => by norm_num [v]
  | false :: s => by have := v_pos_lt s; simp only [v]; constructor <;> linarith
  | true :: s => by have := v_pos_lt s; simp only [v]; constructor <;> linarith

theorem v_dense : ∀ s t, v s < v t → ∃ u, v s < v u ∧ v u < v t
  | [], [], h => absurd h (lt_irrefl _)
  | [], false :: t, h => by
      have := v_pos_lt t; simp only [v] at h; exfalso; linarith
  | [], true :: t, _ => ⟨true :: false :: t, by
      have := v_pos_lt t; simp only [v]; constructor <;> linarith⟩
  | false :: s, [], _ => ⟨false :: true :: s, by
      have := v_pos_lt s; simp only [v]; constructor <;> linarith⟩
  | false :: s, false :: t, h => by
      simp only [v] at h
      obtain ⟨u, hu₁, hu₂⟩ := v_dense s t (by linarith)
      exact ⟨false :: u, by simp only [v]; constructor <;> linarith⟩
  | false :: s, true :: t, _ => ⟨[], by
      have := v_pos_lt s; have := v_pos_lt t; simp only [v]; constructor <;> linarith⟩
  | true :: s, [], h => by
      have := v_pos_lt s; simp only [v] at h; exfalso; linarith
  | true :: s, false :: t, h => by
      have := v_pos_lt s; have := v_pos_lt t; simp only [v] at h; exfalso; linarith
  | true :: s, true :: t, h => by
      simp only [v] at h
      obtain ⟨u, hu₁, hu₂⟩ := v_dense s t (by linarith)
      exact ⟨true :: u, by simp only [v]; constructor <;> linarith⟩

/-- The set of dyadic tree values. -/
abbrev D : Set ℚ := Set.range v

instance : Nonempty D := ⟨⟨v [], [], rfl⟩⟩

instance : DenselyOrdered D :=
  ⟨by
    rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩ h
    obtain ⟨u, hu₁, hu₂⟩ := v_dense s t h
    exact ⟨⟨v u, u, rfl⟩, hu₁, hu₂⟩⟩

instance : NoMaxOrder D :=
  ⟨by
    rintro ⟨_, s, rfl⟩
    refine ⟨⟨v (true :: s), _, rfl⟩, ?_⟩
    show v s < v (true :: s)
    have := v_pos_lt s; simp only [v]; linarith⟩

instance : NoMinOrder D :=
  ⟨by
    rintro ⟨_, s, rfl⟩
    refine ⟨⟨v (false :: s), _, rfl⟩, ?_⟩
    show v (false :: s) < v s
    have := v_pos_lt s; simp only [v]; linarith⟩

theorem emb_rat_D : Emb ℚ D := Emb.ofIso (Order.iso_of_countable_dense ℚ D).some

variable {X : Type u} [LinearOrder X]

/-- The tree map `s ↦ F_{s₁} (… (F_{sₖ} q))`. -/
def phi (F : Bool → X → X) (q : X) : List Bool → X
  | [] => q
  | b :: s => F b (phi F q s)

theorem phi_lt (F : Bool → X → X) (q : X) (hF : ∀ b, StrictMono (F b))
    (h0 : ∀ z, F false z < q) (h1 : ∀ z, q < F true z) :
    ∀ s t, v s < v t → phi F q s < phi F q t
  | [], [], h => absurd h (lt_irrefl _)
  | [], false :: t, h => by
      have := v_pos_lt t; simp only [v] at h; exfalso; linarith
  | [], true :: _, _ => h1 _
  | false :: _, [], _ => h0 _
  | false :: s, false :: t, h => by
      simp only [v] at h
      exact hF false (phi_lt F q hF h0 h1 s t (by linarith))
  | false :: _, true :: _, _ => (h0 _).trans (h1 _)
  | true :: s, [], h => by
      have := v_pos_lt s; simp only [v] at h; exfalso; linarith
  | true :: s, false :: t, h => by
      have := v_pos_lt s; have := v_pos_lt t; simp only [v] at h; exfalso; linarith
  | true :: s, true :: t, h => by
      simp only [v] at h
      exact hF true (phi_lt F q hF h0 h1 s t (by linarith))

/-- Core of Lemma 13.2: a point `q` with two strictly monotone self-maps of `X`
landing strictly below / strictly above `q` forces `ℚ ≤ X`. -/
theorem emb_rat_of_sandwich (q : X) (F₀ F₁ : X → X) (hF₀ : StrictMono F₀)
    (hF₁ : StrictMono F₁) (h0 : ∀ z, F₀ z < q) (h1 : ∀ z, q < F₁ z) : Emb ℚ X := by
  let F : Bool → X → X := fun b => if b then F₁ else F₀
  have hF : ∀ b, StrictMono (F b) := by intro b; cases b <;> assumption
  refine emb_rat_D.trans (Emb.ofStrictMono (fun x : D => phi F q x.2.choose) ?_)
  intro x y hxy
  apply phi_lt F q hF h0 h1
  rw [x.2.choose_spec, y.2.choose_spec]
  exact hxy

/-- **Lemma 13.2.** If `X + 1 + X ≤ X` then `ℚ ≤ X`. -/
theorem emb_rat_of_emb_sum_pt_sum (h : Emb (X ⊕ₗ Unit ⊕ₗ X) X) : Emb ℚ X := by
  obtain ⟨f⟩ := h
  refine emb_rat_of_sandwich (f (toLex (inr (toLex (inl ())))))
    (fun z => f (toLex (inl z))) (fun z => f (toLex (inr (toLex (inr z)))))
    (fun a b hab => f.strictMono (Lex.inl_strictMono hab))
    (fun a b hab => f.strictMono (Lex.inr_strictMono (Lex.inr_strictMono hab)))
    (fun z => f.strictMono (Lex.inl_lt_inr _ _))
    (fun z => f.strictMono (Lex.inr_strictMono (Lex.inl_lt_inr _ _)))

/-- **NSA.** A scattered right-indecomposable order satisfies `X + 1 ≰ X`. -/
theorem not_emb_sum_pt_of_rightIndec (hs : Scattered X) (hr : RightIndec X) :
    ¬ Emb (X ⊕ₗ Unit) X := by
  rintro ⟨g⟩
  set q := g (toLex (inr ()))
  by_cases hne : (Set.Ioi q).Nonempty
  · obtain ⟨k⟩ := hr (Set.Ioi q) (fun a b hab ha => lt_of_lt_of_le ha hab) hne
    exact hs (emb_rat_of_sandwich q (fun z => g (toLex (inl z))) (fun z => (k z : X))
      (fun a b hab => g.strictMono (Lex.inl_strictMono hab))
      (fun a b hab => Subtype.coe_lt_coe.2 (k.strictMono hab))
      (fun z => g.strictMono (Lex.inl_lt_inr _ _)) (fun z => (k z).2))
  · obtain ⟨k⟩ := hr (Set.Ici q) (fun a b hab ha => le_trans ha hab) ⟨q, le_refl q⟩
    have hsub : ∀ x : Set.Ici q, (x : X) = q := by
      intro x
      by_contra hx
      exact hne ⟨x, lt_of_le_of_ne x.2 (Ne.symm hx)⟩
    have h1 : k q = k (g (toLex (inl q))) := Subtype.ext (by rw [hsub, hsub])
    have h2 := g.injective (k.injective h1)
    exact absurd h2.symm (by simp)

/-- **NSA, mirror.** A scattered left-indecomposable order satisfies `1 + X ≰ X`. -/
theorem not_emb_pt_sum_of_leftIndec (hs : Scattered X) (hl : LeftIndec X) :
    ¬ Emb (Unit ⊕ₗ X) X := by
  rintro ⟨g⟩
  set q := g (toLex (inl ()))
  by_cases hne : (Set.Iio q).Nonempty
  · obtain ⟨k⟩ := hl (Set.Iio q) (fun a b hab ha => lt_of_le_of_lt hab ha) hne
    exact hs (emb_rat_of_sandwich q (fun z => (k z : X)) (fun z => g (toLex (inr z)))
      (fun a b hab => Subtype.coe_lt_coe.2 (k.strictMono hab))
      (fun a b hab => g.strictMono (Lex.inr_strictMono hab))
      (fun z => (k z).2) (fun z => g.strictMono (Lex.inl_lt_inr _ _)))
  · obtain ⟨k⟩ := hl (Set.Iic q) (fun a b hab ha => le_trans hab ha) ⟨q, le_refl q⟩
    have hsub : ∀ x : Set.Iic q, (x : X) = q := by
      intro x
      by_contra hx
      exact hne ⟨x, lt_of_le_of_ne x.2 hx⟩
    have h1 : k q = k (g (toLex (inr q))) := Subtype.ext (by rw [hsub, hsub])
    have h2 := g.injective (k.injective h1)
    exact absurd h2 (by simp)

end NSA
end LOEmb

