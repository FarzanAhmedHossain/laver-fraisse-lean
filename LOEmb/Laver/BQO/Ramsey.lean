import LOEmb.Laver.BQO.Basic

/-!
# Clopen Ramsey theorem and closure properties of bqo

Blueprint §3, A2 (`LOEmb/Laver/BQO/Ramsey.lean`).

* `clopen_ramsey`: the Nash-Williams / Galvin–Prikry theorem for clopen (= locally constant)
  colourings of `InfSeq`, proved by the accept/reject (Galvin–Prikry) method. This is the
  Ramsey input that Laver 1971 §1 takes from Nash-Williams (the partition theorem for barriers).
* `finite_ramsey`: finitely many colours.
* A3.4–A3.6: finite quasi-orders are bqo, bqo is closed under disjoint sums and products
  (Laver 1971 §1, the standard closure properties of bqo listed there; Pequignot §3).
-/

universe u v w

namespace Laver

variable {α : Type*} {β : Type*}

namespace RamseyAux

variable (c : InfSeq → Bool)

def Good (k : ℕ) (σ : ℕ → ℕ) (B : InfSeq) : Prop :=
  ∃ b, ∀ X : InfSeq, (∀ i < k, X i = σ i) → (∀ j, X (k + j) ∈ Set.range B) → c X = b

def P (k : ℕ) (σ : ℕ → ℕ) (A : InfSeq) : Prop :=
  ∃ B : InfSeq, Set.range B ⊆ Set.range A ∧ Good c k σ B

theorem diag (k : ℕ) (σ : ℕ → ℕ) (A : InfSeq)
    (h : ∀ A' : InfSeq, Set.range A' ⊆ Set.range A →
      P c (k+1) (Function.update σ k (A' 0)) (shift A')) : P c k σ A := by
  have h' : ∀ A' : {A' : InfSeq // Set.range A' ⊆ Set.range A}, ∃ B : InfSeq, ∃ col : Bool,
      Set.range B ⊆ Set.range (shift A'.1) ∧ ∀ X : InfSeq,
        (∀ i < k + 1, X i = Function.update σ k (A'.1 0) i) →
        (∀ j, X (k + 1 + j) ∈ Set.range B) → c X = col := by
    intro A'
    obtain ⟨B, hB, col, hcol⟩ := h A'.1 A'.2
    exact ⟨B, col, hB, hcol⟩
  choose Bf colf hBf hcolf using h'
  have hsh : ∀ A' : InfSeq, Set.range (shift A') ⊆ Set.range A' := by
    rintro A' _ ⟨i, rfl⟩; exact ⟨i+1, rfl⟩
  let D : ℕ → {A' : InfSeq // Set.range A' ⊆ Set.range A} := fun m =>
    Nat.rec ⟨A, subset_rfl⟩ (fun _ d => ⟨Bf d, ((hBf d).trans (hsh _)).trans d.2⟩) m
  have hD : ∀ m, D (m+1) = ⟨Bf (D m), ((hBf (D m)).trans (hsh _)).trans (D m).2⟩ := fun m => rfl
  let b : ℕ → ℕ := fun m => (D m).1 0
  have hgt : ∀ m, ∀ x ∈ Set.range (D (m+1)).1, b m < x := by
    intro m x hx
    rw [hD] at hx
    obtain ⟨i, rfl⟩ := hBf _ hx
    simp only [shift_apply, b]
    exact (D m).1.strictMono (Nat.succ_pos i)
  have hbmono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun m => hgt m _ ⟨0, rfl⟩
  have hdec : ∀ m m', m ≤ m' → Set.range (D m').1 ⊆ Set.range (D m).1 := by
    intro m m' hmm
    induction m', hmm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m' _ ih =>
      refine subset_trans ?_ ih
      rw [hD]; exact (hBf _).trans (hsh _)
  have hmem : ∀ m m', m < m' → b m' ∈ Set.range (D (m+1)).1 :=
    fun m m' hmm => hdec (m+1) m' hmm ⟨0, rfl⟩
  have hfreq : ∃ᶠ m in Filter.atTop, colf (D m) = true ∨ colf (D m) = false :=
    Filter.Frequently.of_forall fun m => by cases colf (D m) <;> simp
  rw [Filter.frequently_or_distrib] at hfreq
  have key : ∀ col : Bool, (∃ᶠ m in Filter.atTop, colf (D m) = col) → P c k σ A := by
    intro col hc
    obtain ⟨φ, hφ, hφc⟩ := Filter.extraction_of_frequently_atTop hc
    let B : InfSeq := OrderEmbedding.ofStrictMono (fun i => b (φ i)) (hbmono.comp hφ)
    refine ⟨B, ?_, col, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (D (φ i)).2 ⟨0, rfl⟩
    · intro X hX1 hX2
      obtain ⟨i0, hi0⟩ := hX2 0
      simp only [add_zero, B, OrderEmbedding.coe_ofStrictMono] at hi0
      rw [← hφc i0]
      have := hcolf (D (φ i0)) X ?_ ?_
      · exact this
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [Function.update_of_ne (by omega)]; exact hX1 i hi
        · simp only [Function.update_self]; exact hi0.symm
      · intro j
        obtain ⟨i1, hi1⟩ := hX2 (j + 1)
        simp only [B, OrderEmbedding.coe_ofStrictMono] at hi1
        have hlt : X k < X (k + 1 + j) := X.strictMono (by omega)
        rw [← hi0, show k + 1 + j = k + (j + 1) by omega, ← hi1] at hlt
        have hlt' : φ i0 < φ i1 := hbmono.lt_iff_lt.mp hlt
        have := hmem _ _ hlt'
        rw [hD] at this
        rw [show k + 1 + j = k + (j + 1) by omega, ← hi1]
        exact this
  rcases hfreq with hc | hc
  · exact key true hc
  · exact key false hc

theorem main (hc : LocConst c) (σ0 : ℕ → ℕ) (A0 : InfSeq) : P c 0 σ0 A0 := by
  by_contra h0
  have step : ∀ k σ A, ¬ P c k σ A → ∃ A' : InfSeq, Set.range A' ⊆ Set.range A ∧
      ¬ P c (k+1) (Function.update σ k (A' 0)) (shift A') := by
    intro k σ A hP
    by_contra hcon
    push Not at hcon
    exact hP (diag c k σ A hcon)
  classical
  let chooseA : ℕ → (ℕ → ℕ) → InfSeq → InfSeq := fun k σ A =>
    if h : ¬ P c k σ A then Classical.choose (step k σ A h) else A
  let st : ℕ → (ℕ → ℕ) × InfSeq := fun m =>
    Nat.rec (σ0, A0) (fun m s => (Function.update s.1 m (chooseA m s.1 s.2 0),
      shift (chooseA m s.1 s.2))) m
  have hst : ∀ m, st (m+1) = (Function.update (st m).1 m (chooseA m (st m).1 (st m).2 0),
      shift (chooseA m (st m).1 (st m).2)) := fun m => rfl
  have inv : ∀ m, ¬ P c m (st m).1 (st m).2 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [hst]
      have := Classical.choose_spec (step m _ _ ih)
      simp only [chooseA, ih, not_false_eq_true, ↓reduceDIte]
      exact this.2
  have hsub : ∀ m, Set.range (chooseA m (st m).1 (st m).2) ⊆ Set.range (st m).2 := by
    intro m
    have := Classical.choose_spec (step m _ _ (inv m))
    simp only [chooseA, inv m, not_false_eq_true, ↓reduceDIte]
    exact this.1
  let n : ℕ → ℕ := fun m => chooseA m (st m).1 (st m).2 0
  have hn : StrictMono n := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    obtain ⟨i, hi⟩ := hsub (m+1) ⟨0, rfl⟩
    simp only [n]
    rw [← hi]
    rw [hst]
    simp only [shift_apply]
    exact (chooseA m (st m).1 (st m).2).strictMono (Nat.succ_pos i)
  have hσ : ∀ m, ∀ i < m, (st m).1 i = n i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      rw [hst]; dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne (by omega)]; exact ih i hi
      · simp [n]
  let X : InfSeq := OrderEmbedding.ofStrictMono n hn
  obtain ⟨N, hN⟩ := hc X
  exact inv N ⟨(st N).2, subset_rfl, c X, fun Y hY _ => hN Y fun i hi => by
    rw [hY i hi, hσ N i hi]; rfl⟩

end RamseyAux

/-- A4: clopen Ramsey (Nash-Williams / Galvin–Prikry for clopen sets). -/
theorem clopen_ramsey (c : InfSeq → Bool) (hc : LocConst c) :
    ∃ w : InfSeq, ∃ b : Bool, ∀ X : InfSeq, c (X.trans w) = b := by
  obtain ⟨B, -, b, hb⟩ := RamseyAux.main c hc id (RelEmbedding.refl _)
  exact ⟨B, b, fun X => hb _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun j => ⟨X (0 + j), rfl⟩)⟩

/-- Clopen Ramsey with finitely many colours. -/
theorem finite_ramsey {β : Type*} [Finite β] (c : InfSeq → β) (hc : LocConst c) :
    ∃ w : InfSeq, ∃ b : β, ∀ X : InfSeq, c (X.trans w) = b := by
  classical
  have : Fintype β := Fintype.ofFinite β
  suffices H : ∀ S : Finset β, ∀ c : InfSeq → β, LocConst c → (∀ X, c X ∈ S) →
      ∃ w : InfSeq, ∃ b : β, ∀ X : InfSeq, c (X.trans w) = b from
    H Finset.univ c hc (fun _ => Finset.mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty => intro c _ hS; exact absurd (hS (RelEmbedding.refl _)) (Finset.notMem_empty _)
  | insert a S _ ih =>
    intro c hc hS
    obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X => decide (c X = a)) (hc.comp (fun x => decide (x = a)))
    cases b with
    | true => exact ⟨w, a, fun X => of_decide_eq_true (hb X)⟩
    | false =>
      obtain ⟨w', b', hb'⟩ := ih (fun X => c (X.trans w)) (hc.restrict w) fun X => by
        have h1 := of_decide_eq_false (hb X)
        rcases Finset.mem_insert.mp (hS (X.trans w)) with h | h
        · exact absurd h h1
        · exact h
      exact ⟨w'.trans w, b', fun X => hb' X⟩

-- DEVIATION: `[IsRefl α r]` replaced by `[Std.Refl r]` (Mathlib on this toolchain has removed
-- `IsRefl` in favour of `Std.Refl`). Same mathematical content.
/-- A3.4: finite reflexive relations are bqo. -/
theorem isBQO_of_finite [Finite α] (r : α → α → Prop) [Std.Refl r] : IsBQO r := by
  intro f hf
  obtain ⟨w, b, hb⟩ := finite_ramsey f hf
  refine ⟨w, ?_⟩
  have h1 : f w = b := hb (RelEmbedding.refl _)
  have h2 : f (shift w) = b := hb (shift (RelEmbedding.refl _))
  rw [h1, h2]
  exact refl_of r b

/-- A3.5: disjoint sums of bqo relations are bqo. -/
theorem IsBQO.sum {r : α → α → Prop} {s : β → β → Prop} (hr : IsBQO r) (hs : IsBQO s) :
    IsBQO (Sum.LiftRel r s) := by
  intro f hf
  obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X => (f X).isLeft) (hf.comp Sum.isLeft)
  cases b with
  | true =>
    obtain ⟨a0, ha0⟩ : ∃ a0, f ((RelEmbedding.refl _).trans w) = Sum.inl a0 :=
      Sum.isLeft_iff.mp (hb _)
    have hval : ∀ X : InfSeq, f (X.trans w) = Sum.inl (Sum.elim id (fun _ => a0) (f (X.trans w))) := by
      intro X
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (hb X)
      rw [ha]; rfl
    obtain ⟨X, hX⟩ := hr (fun X : InfSeq => Sum.elim id (fun _ => a0) (f (X.trans w)))
      ((hf.restrict w).comp _)
    refine ⟨X.trans w, ?_⟩
    rw [hval X, shift_trans, hval (shift X)]
    exact Sum.LiftRel.inl hX
  | false =>
    obtain ⟨b0, hb0⟩ : ∃ b0, f ((RelEmbedding.refl _).trans w) = Sum.inr b0 :=
      Sum.isRight_iff.mp (by simpa using hb ((RelEmbedding.refl _)))
    have hval : ∀ X : InfSeq, f (X.trans w) = Sum.inr (Sum.elim (fun _ => b0) id (f (X.trans w))) := by
      intro X
      obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (by simpa using hb X)
      rw [ha]; rfl
    obtain ⟨X, hX⟩ := hs (fun X : InfSeq => Sum.elim (fun _ => b0) id (f (X.trans w)))
      ((hf.restrict w).comp _)
    refine ⟨X.trans w, ?_⟩
    rw [hval X, shift_trans, hval (shift X)]
    exact Sum.LiftRel.inr hX

/-- A3.6: products of bqo relations are bqo. -/
theorem IsBQO.prod {r : α → α → Prop} {s : β → β → Prop} (hr : IsBQO r) (hs : IsBQO s) :
    IsBQO (fun p q : α × β => r p.1 q.1 ∧ s p.2 q.2) := by
  classical
  intro f hf
  obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X => decide (r (f X).1 (f (shift X)).1))
    ((hf.prod hf.shift).comp (fun p : (α × β) × (α × β) => decide (r p.1.1 p.2.1)))
  cases b with
  | false =>
    obtain ⟨X, hX⟩ := hr (fun X : InfSeq => (f (X.trans w)).1) ((hf.restrict w).comp _)
    exact absurd hX (of_decide_eq_false (hb X))
  | true =>
    obtain ⟨X, hX⟩ := hs (fun X : InfSeq => (f (X.trans w)).2) ((hf.restrict w).comp _)
    exact ⟨X.trans w, of_decide_eq_true (hb X), hX⟩

theorem BQO.sum [Preorder α] [Preorder β] (h₁ : BQO α) (h₂ : BQO β) : BQO (α ⊕ β) :=
  (IsBQO.sum h₁ h₂).mono fun _ _ h => Sum.le_def.mpr h

theorem BQO.prod [Preorder α] [Preorder β] (h₁ : BQO α) (h₂ : BQO β) : BQO (α × β) :=
  (IsBQO.prod h₁ h₂).mono fun _ _ h => Prod.mk_le_mk.mpr h

end Laver
