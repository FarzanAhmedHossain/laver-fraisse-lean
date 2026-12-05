import LOEmb.Basic

/-!
# Scattered and σ-scattered linear orders

Blueprint §4, B2 (`LOEmb/Laver/Order/Scattered.lean`).

`Scattered α := ¬ Emb ℚ α` comes from `LOEmb/Basic.lean`. A linear order is *σ-scattered*
(Laver 1971, §1: "a countable union of scattered types") if it is a countable union of
scattered subsets.

Contents: basic closure properties; Laver 3.2(i) (a scattered sum of scattered orders is
scattered, `scattered_sigma`) and its σ-scattered analogue (`SigmaScattered.sigma`);
countable orders are σ-scattered (the link to Fraïssé's conjecture).
-/

universe u v w

namespace Laver

open LOEmb

/-- `α` is a countable union of scattered subsets. -/
def SigmaScattered (α : Type u) [LinearOrder α] : Prop :=
  ∃ S : ℕ → Set α, (⋃ n, S n) = Set.univ ∧ ∀ n, Scattered (S n)

section

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

theorem Scattered.subset (h : Scattered α) (S : Set α) : Scattered S :=
  h.of_emb ⟨OrderEmbedding.subtype _⟩

private theorem emb_of_subset {s t : Set α} (h : s ⊆ t) : Emb s t :=
  Emb.ofStrictMono (Set.inclusion h) (fun _ _ hab => hab)

theorem scattered_of_wellFoundedLT [WellFoundedLT α] : Scattered α := by
  rintro ⟨f⟩
  obtain ⟨q, -, hq⟩ := (f.wellFounded (wellFounded_lt (α := α))).has_min Set.univ
    ⟨0, Set.mem_univ _⟩
  exact hq (q - 1) (Set.mem_univ _) (by linarith)

theorem scattered_of_wellFoundedGT [WellFoundedGT α] : Scattered α :=
  scattered_dual_iff.1 scattered_of_wellFoundedLT

theorem scattered_of_finite [Finite α] : Scattered α := by
  rintro ⟨f⟩
  have : Finite ℚ := Finite.of_injective f f.injective
  exact not_finite ℚ

private theorem sigma_mk_lt_mk {I : Type u} [LinearOrder I] {A : I → Type v}
    [∀ i, LinearOrder (A i)] {i : I} {a b : A i}
    (h : (toLex (⟨i, a⟩ : Σ i, A i)) < toLex ⟨i, b⟩) : a < b := by
  rcases Sigma.Lex.lt_def.1 h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

/-- Core of Laver 3.2(i): a copy of `ℚ` inside an indexed sum yields a copy of `ℚ` either
among the indices used or inside a single block. -/
private theorem rat_in_sigma {I : Type u} [LinearOrder I] {A : I → Type v}
    [∀ i, LinearOrder (A i)] (f : ℚ ↪o Σₗ i, A i) :
    Emb ℚ (Set.range (fun q => (f q).1)) ∨
      ∃ i, Emb ℚ {a : A i | toLex (⟨i, a⟩ : Σ i, A i) ∈ Set.range f} := by
  set p : ℚ → I := fun q => (f q).1 with hp
  have hmono : Monotone p := by
    intro q q' hqq'
    rcases Sigma.Lex.le_def.1 (f.monotone hqq') with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  by_cases hinj : Function.Injective p
  · left
    have hsm : StrictMono p := hmono.strictMono_of_injective hinj
    exact Emb.ofStrictMono (fun q => ⟨p q, q, rfl⟩) (fun _ _ h => hsm h)
  · right
    obtain ⟨q₁, q₂, heq, hne⟩ : ∃ q₁ q₂, p q₁ = p q₂ ∧ q₁ ≠ q₂ := by
      by_contra hc
      push Not at hc
      exact hinj fun a b h => by_contra fun hab => hab (hc a b h)
    wlog hlt : q₁ < q₂ generalizing q₁ q₂
    · exact this q₂ q₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨p q₁, ?_⟩
    have hfib : ∀ q : Set.Ioo q₁ q₂, ∃ a : A (p q₁), f q = toLex (⟨p q₁, a⟩ : Σ i, A i) := by
      intro q
      have h1 : p q = p q₁ := le_antisymm (heq ▸ hmono q.2.2.le) (hmono q.2.1.le)
      simp only [hp] at h1
      revert h1
      generalize f q = x
      intro h1
      obtain ⟨j, b⟩ := x
      simp only at h1
      subst h1
      exact ⟨b, rfl⟩
    choose g hg using hfib
    have : Nontrivial (Set.Ioo q₁ q₂) := by
      obtain ⟨m, hm1, hm2⟩ := exists_between hlt
      obtain ⟨m', hm1', hm2'⟩ := exists_between hm2
      exact ⟨⟨⟨m, hm1, hm2⟩, ⟨m', hm1.trans hm1', hm2'⟩, fun h => (ne_of_lt hm1')
        (congrArg Subtype.val h)⟩⟩
    have e1 : Emb ℚ (Set.Ioo q₁ q₂) := Order.embedding_from_countable_to_dense ℚ _
    refine e1.trans (Emb.ofStrictMono (fun q => ⟨g q, q, hg q⟩) ?_)
    intro x y hxy
    have : f x < f y := f.strictMono hxy
    rw [hg x, hg y] at this
    exact sigma_mk_lt_mk (A := A) this

/-- Laver 3.2(i): a scattered sum of scattered orders is scattered. -/
theorem scattered_sigma {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
    (hI : Scattered I) (hA : ∀ i, Scattered (A i)) : Scattered (Σₗ i, A i) := by
  rintro ⟨f⟩
  rcases rat_in_sigma f with h | ⟨i, h⟩
  · exact Scattered.subset hI _ h
  · exact Scattered.subset (hA i) _ h

theorem SigmaScattered.of_emb (h : Emb α β) (hβ : SigmaScattered β) : SigmaScattered α := by
  obtain ⟨f⟩ := h
  obtain ⟨T, hT, hTs⟩ := hβ
  refine ⟨fun n => f ⁻¹' T n, ?_, fun n => (hTs n).of_emb ?_⟩
  · ext x
    have : f x ∈ ⋃ n, T n := hT ▸ Set.mem_univ _
    simpa using this
  · exact Emb.ofStrictMono (fun x => ⟨f x.1, x.2⟩) (fun _ _ hab => f.strictMono hab)

theorem SigmaScattered.subset (h : SigmaScattered α) (S : Set α) : SigmaScattered S :=
  SigmaScattered.of_emb ⟨OrderEmbedding.subtype _⟩ h

theorem sigmaScattered_of_countable [Countable α] : SigmaScattered α := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  refine ⟨fun n => e ⁻¹' {n}, ?_, fun n => ?_⟩
  · ext x; simp
  · have : Subsingleton (e ⁻¹' {n}) := ⟨fun x y => Subtype.ext (he (x.2.trans y.2.symm))⟩
    have : Finite (e ⁻¹' {n}) := Finite.of_subsingleton
    exact scattered_of_finite

theorem Scattered.sigmaScattered (h : Scattered α) : SigmaScattered α := by
  exact ⟨fun _ => Set.univ, Set.iUnion_const _, fun _ => Scattered.subset h _⟩

theorem SigmaScattered.sigma {I : Type u} [LinearOrder I] {A : I → Type u}
    [∀ i, LinearOrder (A i)] (hI : SigmaScattered I) (hA : ∀ i, SigmaScattered (A i)) :
    SigmaScattered (Σₗ i, A i) := by
  obtain ⟨M, hM, hMs⟩ := hI
  choose N hN hNs using hA
  let P : ℕ → ℕ → Set (Σₗ i, A i) := fun n k => {x | x.1 ∈ M n ∧ x.2 ∈ N x.1 k}
  refine ⟨fun m => P m.unpair.1 m.unpair.2, ?_, fun m => ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have h1 : x.1 ∈ ⋃ n, M n := hM ▸ Set.mem_univ _
    have h2 : x.2 ∈ ⋃ k, N x.1 k := (hN x.1) ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
    exact ⟨Nat.pair n k, by simpa [P] using ⟨hn, hk⟩⟩
  · rintro ⟨f⟩
    set n := m.unpair.1
    set k := m.unpair.2
    let g : ℚ ↪o Σₗ i, A i := f.trans (OrderEmbedding.subtype _)
    have hg : ∀ q, g q ∈ P n k := fun q => (f q).2
    rcases rat_in_sigma g with h | ⟨i, h⟩
    · refine hMs n (h.trans (emb_of_subset ?_))
      rintro _ ⟨q, rfl⟩
      exact (hg q).1
    · refine hNs i k (h.trans (emb_of_subset ?_))
      rintro a ⟨q, hq⟩
      have := (hg q).2
      rw [hq] at this
      exact this

theorem SigmaScattered.dual (h : SigmaScattered α) : SigmaScattered αᵒᵈ := by
  obtain ⟨S, hS, hSs⟩ := h
  refine ⟨fun n => OrderDual.ofDual ⁻¹' S n, ?_, fun n => ?_⟩
  · ext x
    have : OrderDual.ofDual x ∈ ⋃ n, S n := hS ▸ Set.mem_univ _
    simpa using this
  · refine (scattered_dual_iff.2 (hSs n)).of_emb ?_
    exact Emb.ofStrictMono (fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩)
      (fun _ _ hab => hab)

end

end Laver
