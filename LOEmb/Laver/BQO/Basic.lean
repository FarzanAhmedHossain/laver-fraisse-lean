import Mathlib

/-!
# Better-quasi-orders: basic definitions

Blueprint §3, A1 (`LOEmb/Laver/BQO/Basic.lean`).

We define bqo via *locally constant maps* on `InfSeq = ℕ ↪o ℕ` (increasing enumerations of
infinite subsets of `ℕ`) together with the shift `X ↦ X ∖ {min X}` (Simpson / Pequignot,
`peq2/p.txt`). This replaces Nash-Williams' barrier definition used in Laver 1971, §1–2; the
equivalence with the block definition is `Laver.isBQO_iff_block` in `BQO/Fronts.lean`.

Contents:
* `InfSeq`, `succEmb`, `shift`, `LocConst`, `IsBad`, `IsBQO`, `BQO`;
* closure properties of locally constant maps;
* bqo ⇒ wqo (Laver 1971 §1, the remark after the definition of bqo; blueprint A3.1);
* reflection along homomorphisms (A3.3), subtypes, `ULift`;
* well-orders and `Cardinal` are bqo (A3.2);
* wqo induction on label sets (A3.7, used in `Main/Decomp`, Laver Thm 4.5).
-/

universe u v w

namespace Laver

/-- Infinite subsets of `ℕ`, via their increasing enumeration. -/
abbrev InfSeq := ℕ ↪o ℕ

/-- The successor embedding `n ↦ n + 1`. -/
def succEmb : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (· + 1) (fun _ _ h => Nat.add_lt_add_right h 1)

/-- The shift of an infinite set: drop its least element. -/
def shift (X : InfSeq) : InfSeq := succEmb.trans X

@[simp] theorem shift_apply (X : InfSeq) (n : ℕ) : shift X n = X (n + 1) := rfl

theorem shift_trans (X w : InfSeq) : shift (X.trans w) = (shift X).trans w := rfl

/-- `f` is locally constant: `f X` depends only on a finite initial segment of `X`. -/
def LocConst {β : Sort*} (f : InfSeq → β) : Prop :=
  ∀ X : InfSeq, ∃ n, ∀ Y : InfSeq, (∀ i < n, Y i = X i) → f Y = f X

/-- `f` is bad for `r`: never `r (f X) (f (shift X))`. -/
def IsBad {α : Type*} (r : α → α → Prop) (f : InfSeq → α) : Prop :=
  ∀ X, ¬ r (f X) (f (shift X))

/-- `r` is a better-quasi-order relation: every locally constant map is good. -/
def IsBQO {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ f : InfSeq → α, LocConst f → ∃ X, r (f X) (f (shift X))

/-- A type with `≤` is bqo. -/
abbrev BQO (α : Type*) [LE α] : Prop := IsBQO (α := α) (· ≤ ·)

variable {α : Type*} {β : Type*} {r : α → α → Prop}

theorem LocConst.comp {f : InfSeq → α} (g : α → β) (hf : LocConst f) : LocConst (g ∘ f) := by
  intro X
  obtain ⟨n, hn⟩ := hf X
  exact ⟨n, fun Y hY => by simp [Function.comp, hn Y hY]⟩

theorem LocConst.shift {f : InfSeq → α} (hf : LocConst f) : LocConst (fun X => f (shift X)) := by
  intro X
  obtain ⟨n, hn⟩ := hf (Laver.shift X)
  refine ⟨n + 1, fun Y hY => hn _ fun i hi => ?_⟩
  simpa using hY (i + 1) (by omega)

theorem LocConst.prod {f : InfSeq → α} {g : InfSeq → β} (hf : LocConst f) (hg : LocConst g) :
    LocConst (fun X => (f X, g X)) := by
  intro X
  obtain ⟨n, hn⟩ := hf X
  obtain ⟨m, hm⟩ := hg X
  refine ⟨max n m, fun Y hY => ?_⟩
  dsimp only
  rw [hn Y fun i hi => hY i (by omega), hm Y fun i hi => hY i (by omega)]

theorem LocConst.restrict {f : InfSeq → α} (hf : LocConst f) (w : InfSeq) :
    LocConst (fun X => f (X.trans w)) := by
  intro X
  obtain ⟨n, hn⟩ := hf (X.trans w)
  refine ⟨n, fun Y hY => hn _ fun i hi => ?_⟩
  simp [hY i hi]

theorem IsBad.restrict {f : InfSeq → α} (hf : IsBad r f) (w : InfSeq) :
    IsBad r (fun X => f (X.trans w)) := by
  intro X
  exact hf _

theorem not_isBQO_iff : ¬ IsBQO r ↔ ∃ f, LocConst f ∧ IsBad r f := by
  simp [IsBQO, IsBad]

/-- A3.1: bqo ⇒ wqo. -/
theorem IsBQO.wellQuasiOrdered (h : IsBQO r) : WellQuasiOrdered r := by
  intro q
  obtain ⟨X, hX⟩ := h (fun X => q (X 0)) (fun X => ⟨1, fun Y hY => by dsimp only; rw [hY 0 (by omega)]⟩)
  exact ⟨X 0, X 1, X.strictMono (by omega), by simpa using hX⟩

/-- A3.3: reflection along a homomorphism. -/
theorem IsBQO.of_reflect {s : β → β → Prop} (σ : β → α) (hσ : ∀ x y, r (σ x) (σ y) → s x y)
    (h : IsBQO r) : IsBQO s := by
  intro f hf
  obtain ⟨X, hX⟩ := h (σ ∘ f) (hf.comp σ)
  exact ⟨X, hσ _ _ hX⟩

theorem IsBQO.mono {s : α → α → Prop} (hrs : ∀ x y, r x y → s x y) (h : IsBQO r) : IsBQO s :=
  h.of_reflect id hrs

theorem BQO.subtype [Preorder α] (h : BQO α) (p : α → Prop) : BQO (Subtype p) :=
  h.of_reflect Subtype.val (fun _ _ hxy => hxy)

theorem BQO.ulift [Preorder α] (h : BQO α) : BQO (ULift.{w} α) :=
  h.of_reflect ULift.down (fun _ _ hxy => hxy)

/-- A3.2: well-orders are bqo. -/
theorem bqo_of_wellFoundedLT (α : Type*) [LinearOrder α] [WellFoundedLT α] : BQO α := by
  intro f _
  by_contra hcon
  push Not at hcon
  have hdec : ∀ n, f (shift^[n+1] (RelEmbedding.refl (α := ℕ) (· ≤ ·))) < f (shift^[n] (RelEmbedding.refl (α := ℕ) (· ≤ ·))) := by
    intro n; rw [Function.iterate_succ_apply']; exact hcon _
  exact (RelEmbedding.natGT _ hdec).not_wellFounded wellFounded_lt

theorem bqo_cardinal : BQO Cardinal.{u} := bqo_of_wellFoundedLT _

/-- A3.7: wqo induction on label sets (used in `Main/Decomp`). -/
theorem wqo_set_induction {Q : Type*} [Preorder Q] (hQ : WellQuasiOrdered (α := Q) (· ≤ ·))
    (P : Set Q → Prop) (h : ∀ R : Set Q, (∀ r ∈ R, P {q ∈ R | ¬ r ≤ q}) → P R) : ∀ R, P R := by
  intro R₀
  by_contra hR₀
  have hex : ∀ R : {R : Set Q // ¬ P R}, ∃ r ∈ R.1, ¬ P {q ∈ R.1 | ¬ r ≤ q} := by
    intro R
    by_contra hc
    push Not at hc
    exact R.2 (h R.1 hc)
  let pt : {R : Set Q // ¬ P R} → Q := fun R => Classical.choose (hex R)
  have pt_mem : ∀ R, pt R ∈ R.1 := fun R => (Classical.choose_spec (hex R)).1
  let next : {R : Set Q // ¬ P R} → {R : Set Q // ¬ P R} := fun R =>
    ⟨{q ∈ R.1 | ¬ pt R ≤ q}, (Classical.choose_spec (hex R)).2⟩
  let seq : ℕ → {R : Set Q // ¬ P R} := fun n => next^[n] ⟨R₀, hR₀⟩
  have seq_succ : ∀ n, seq (n + 1) = next (seq n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have anti : ∀ i k, (seq (i + k)).1 ⊆ (seq i).1 := by
    intro i k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      intro x hx
      rw [← add_assoc, seq_succ] at hx
      exact ih hx.1
  obtain ⟨i, j, hij, hle⟩ := hQ (fun n => pt (seq n))
  have hj : pt (seq j) ∈ (seq (i + 1)).1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    exact anti (i + 1) k (pt_mem _)
  rw [seq_succ] at hj
  exact hj.2 hle

end Laver
