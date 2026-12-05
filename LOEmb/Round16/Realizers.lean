import LOEmb.Round16.AI

/-!
# Round 16, part 2: realizers of Laver codes (report 22.14, 22.15, `lem:prelim:B`)

For a realizer `Φ` of a Laver code (`Laver.Realizes`, `Codes/Defs.lean`):

* `realizer_cases` (**Lemma 22.14**): `Φ` is empty, or `Φ ≡ pt q`, or `Φ ≡` an `R_κ`-sum of
  nonempty members of `𝒦` (`IsRSum`), or `Φ ≡` an `L_κ`-sum of nonempty members of `𝒦`
  (`IsLSum`), or `Φ` is `≡` a nonempty universal shuffle (`IsShuffle`) and `ℚ` embeds in `Φ`.
* `rsum_rightAI`, `lsum_leftAI` (**`lem:prelim:B`**, labelled): `R_κ`-sums are right-
  indecomposable, `L_κ`-sums left-indecomposable.
* `shuffle_cutAI` (**Lemma 22.15, repaired version with `M + M`**): universal shuffles are
  additively indecomposable.
* `realizer_cutAI`: every realizer is (cut-)additively indecomposable.
-/

universe u v w

namespace LOEmb.Round16

open Laver Laver.QLO LOEmb Cardinal Ordinal OrderDual

section

variable {Q : Type w} [Preorder Q]

/-! ## Sub-sums -/

/-- A sub-sum over an index set `S` all of whose blocks lie in `D` embeds in `(Σ A)|D`. -/
theorem sum_sub_le_restrict {I : Type u} [LinearOrder I] (A : I → QLO.{u} Q) (S : Set I)
    (D : Set (sum I A).carrier)
    (hD : ∀ y ∈ S, ∀ t : (A y).carrier, (toLex ⟨y, t⟩ : (sum I A).carrier) ∈ D) :
    sum S (fun y => A y) ≤ (sum I A).restrict D := by
  let f : (Σₗ y : S, (A y).carrier) ↪o (Σₗ i, (A i).carrier) :=
    sigmaLexMapEmb (OrderEmbedding.subtype (· ∈ S)) (fun i => (OrderIso.refl _).toOrderEmbedding)
  refine ⟨OrderEmbedding.ofStrictMono (β := D) (fun x => ⟨f x, ?_⟩)
    (fun a b h => f.strictMono h), fun x => le_rfl⟩
  exact hD _ (ofLex x).1.2 (ofLex x).2

/-- A sum embeds in its sub-sum over `S` along an index self-embedding landing in `S`. -/
theorem sum_le_sum_sub {I : Type u} [LinearOrder I] (A : I → QLO.{u} Q) (S : Set I)
    (h : I ↪o I) (hS : ∀ y, h y ∈ S) (hA : ∀ y, A y ≤ A (h y)) :
    sum I A ≤ sum S (fun y => A y) :=
  sum_le_sum (OrderEmbedding.ofStrictMono (β := S) (fun y => ⟨h y, hS y⟩)
    (fun _ _ hab => h.strictMono hab)) A _ hA

theorem exists_gt_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : κ.ord.ToType) :
    ∃ y, x < y := by
  obtain ⟨y, hy⟩ := bounded_of_mk_lt hκ {x}
    (by rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans_le hκ.aleph0_le)
  exact ⟨y, hy x rfl⟩

/-! ## `R_κ`- and `L_κ`-sums -/

/-- `Φ` is `≡` an `R_κ`-sum (`def:prelim:sums`) of nonempty members of `𝒦`. -/
def IsRSum (κ : Cardinal.{u}) (Φ : QLO.{u} Q) : Prop :=
  κ.IsRegular ∧ ∃ A : κ.ord.ToType → QLO.{u} Q, (∀ a, Nonempty (A a).carrier) ∧
    (∀ a, InK (A a)) ∧ (∀ a a₀, ∃ b, a₀ ≤ b ∧ A a ≤ A b) ∧ LEquiv Φ (sum _ A)

/-- `Φ` is `≡` an `L_κ`-sum (`def:prelim:sums`) of nonempty members of `𝒦`. -/
def IsLSum (κ : Cardinal.{u}) (Φ : QLO.{u} Q) : Prop :=
  κ.IsRegular ∧ ∃ A : (κ.ord.ToType)ᵒᵈ → QLO.{u} Q, (∀ a, Nonempty (A a).carrier) ∧
    (∀ a, InK (A a)) ∧ (∀ a a₀, ∃ b, b ≤ a₀ ∧ A a ≤ A b) ∧ LEquiv Φ (sum _ A)

/-- `lem:prelim:B` (labelled): an unbounded `κ`-sum embeds in each nonempty final segment. -/
theorem rsum_rightAI {κ : Cardinal.{u}} (hκ : κ.IsRegular) (A : κ.ord.ToType → QLO.{u} Q)
    (hu : ∀ a a₀, ∃ b, a₀ ≤ b ∧ A a ≤ A b) : RightAI (sum _ A) := by
  intro F hF ⟨z, hz⟩
  obtain ⟨x₁, hx₁⟩ := exists_gt_toType hκ (ofLex z).1
  obtain ⟨φ⟩ := toType_ord_tail hκ.aleph0_le x₁
  have h1 : sum _ A ≤ sum _ (fun c => A (φ.symm c)) := by
    refine unbounded_sum_le hκ hκ le_rfl A _ (fun c c₀ => ?_) (fun x => ?_)
    · obtain ⟨b, hb, hAb⟩ := hu (φ.symm c) (φ.symm c₀)
      have hb' : b ∈ Set.Ici x₁ := le_trans (φ.symm c₀).2 hb
      refine ⟨φ ⟨b, hb'⟩, ?_, ?_⟩
      · rw [← φ.symm_apply_le]
        exact hb
      · simpa using hAb
    · obtain ⟨b, hb, hAb⟩ := hu x x₁
      refine ⟨φ ⟨b, hb⟩, ?_⟩
      simpa using hAb
  have h2 : sum _ (fun c => A (φ.symm c)) ≤ sum (Set.Ici x₁) (fun y => A y) :=
    (sum_reindex φ.symm (fun y : Set.Ici x₁ => A y)).le
  have h3 : sum (Set.Ici x₁) (fun y => A y) ≤ (sum _ A).restrict F := by
    refine sum_sub_le_restrict A _ F (fun y hy t => hF ?_ hz)
    exact (sigma_lt_of_fst_lt (A := fun i => (A i).carrier) (x := z) (y := toLex ⟨y, t⟩)
      (show (ofLex z).1 < y from lt_of_lt_of_le hx₁ hy)).le
  exact h1.trans (h2.trans h3)

/-- `lem:prelim:B`, mirror (labelled). -/
theorem lsum_leftAI {κ : Cardinal.{u}} (hκ : κ.IsRegular) (A : (κ.ord.ToType)ᵒᵈ → QLO.{u} Q)
    (hu : ∀ a a₀, ∃ b, b ≤ a₀ ∧ A a ≤ A b) : LeftAI (sum _ A) := by
  intro J hJ ⟨z, hz⟩
  obtain ⟨x₁, hx₁⟩ := exists_gt_toType hκ (ofDual (ofLex z).1)
  obtain ⟨φ⟩ := toType_ord_tail hκ.aleph0_le x₁
  let B : (κ.ord.ToType)ᵒᵈ → QLO.{u} Q := fun c => A (toDual (φ.symm (ofDual c)).1)
  have h1 : sum _ A ≤ sum _ B := by
    refine unbounded_sum_le_dual hκ hκ le_rfl A B (fun c c₀ => ?_) (fun x => ?_)
    · obtain ⟨b, hb, hAb⟩ := hu (toDual (φ.symm (ofDual c)).1) (toDual (φ.symm (ofDual c₀)).1)
      have hb' : ofDual b ∈ Set.Ici x₁ :=
        le_trans (φ.symm (ofDual c₀)).2 (show (φ.symm (ofDual c₀)).1 ≤ ofDual b from hb)
      refine ⟨toDual (φ ⟨ofDual b, hb'⟩), ?_, ?_⟩
      · show ofDual c₀ ≤ φ ⟨ofDual b, hb'⟩
        rw [← φ.symm_apply_le]
        exact hb
      · simpa [B] using hAb
    · obtain ⟨b, hb, hAb⟩ := hu x (toDual x₁)
      refine ⟨toDual (φ ⟨ofDual b, hb⟩), ?_⟩
      simpa [B] using hAb
  let S : Set (κ.ord.ToType)ᵒᵈ := {y | x₁ ≤ ofDual y}
  have h2 : sum _ B ≤ sum S (fun y => A y) := by
    refine sum_le_sum (OrderEmbedding.ofStrictMono (β := S)
      (fun c => ⟨toDual (φ.symm (ofDual c)).1, (φ.symm (ofDual c)).2⟩) ?_) B _ (fun c => le_rfl)
    intro a b hab
    exact φ.symm.strictMono hab
  have h3 : sum S (fun y => A y) ≤ (sum _ A).restrict J := by
    refine sum_sub_le_restrict A _ J (fun y hy t => hJ ?_ hz)
    exact (sigma_lt_of_fst_lt (A := fun i => (A i).carrier) (x := toLex ⟨y, t⟩) (y := z)
      (show y < (ofLex z).1 from
        (lt_of_lt_of_le hx₁ (show x₁ ≤ ofDual y from hy) : ofDual (ofLex z).1 < ofDual y))).le
  exact h1.trans (h2.trans h3)

theorem IsRSum.exists_rightAI {κ : Cardinal.{u}} {Φ : QLO.{u} Q} (h : IsRSum κ Φ) :
    ∃ W : QLO.{u} Q, LEquiv Φ W ∧ RightAI W := by
  obtain ⟨hκ, A, -, -, hu, hΦ⟩ := h
  exact ⟨_, hΦ, rsum_rightAI hκ A hu⟩

theorem IsLSum.exists_leftAI {κ : Cardinal.{u}} {Φ : QLO.{u} Q} (h : IsLSum κ Φ) :
    ∃ W : QLO.{u} Q, LEquiv Φ W ∧ LeftAI W := by
  obtain ⟨hκ, A, -, -, hu, hΦ⟩ := h
  exact ⟨_, hΦ, lsum_leftAI hκ A hu⟩

theorem IsRSum.cutAI {κ : Cardinal.{u}} {Φ : QLO.{u} Q} (h : IsRSum κ Φ) : CutAI Φ := by
  obtain ⟨W, hW, hR⟩ := h.exists_rightAI
  exact hR.cutAI.of_lequiv hW.symm

theorem IsLSum.cutAI {κ : Cardinal.{u}} {Φ : QLO.{u} Q} (h : IsLSum κ Φ) : CutAI Φ := by
  obtain ⟨W, hW, hL⟩ := h.exists_leftAI
  exact hL.cutAI.of_lequiv hW.symm

/-! ## Lemma 22.14, nodes `a κ` and `b κ` -/

/-- Lemma 22.14, node `a κ`: the realizer is empty or `≡` an `R_κ`-sum of nonempty realizers. -/
theorem realizes_a_cases {κ : Cardinal.{u}} {I : Type u} {T : I → Code.{u} Q} {Φ : QLO.{u} Q}
    (h : Realizes (.node (.a κ) I T) Φ) : IsEmpty Φ.carrier ∨ IsRSum κ Φ := by
  obtain ⟨hκ, Θ, hΘ, e, -, hu, hΦ⟩ := h
  let K : Set κ.ord.ToType := {x | Nonempty (Θ (e x)).carrier}
  by_cases hK : K.Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := hK
    have hcof : IsCofinal K := by
      intro y
      obtain ⟨b, hb, hAb⟩ := hu x₀ y
      exact ⟨b, nonempty_of_le hAb hx₀, hb⟩
    have hT := typeLT_of_cofinal hκ K hcof
    obtain ⟨ψ0⟩ := wellOrder_iso_toType K
    rw [hT] at ψ0
    let ψ : κ.ord.ToType ≃o K := ψ0.symm
    refine ⟨hκ, fun c => Θ (e (ψ c)), fun c => (ψ c).2, fun c => ⟨T (e (ψ c)), hΘ _⟩, ?_, ?_⟩
    · intro c c₀
      obtain ⟨b, hb, hAb⟩ := hu (ψ c) (ψ c₀)
      have hbK : b ∈ K := nonempty_of_le hAb (ψ c).2
      refine ⟨ψ.symm ⟨b, hbK⟩, ?_, ?_⟩
      · rw [ψ.le_symm_apply]
        exact hb
      · simpa using hAb
    · refine hΦ.trans ?_
      refine ((sum_restrict_index _ K (fun x hx => not_nonempty_iff.1 hx)).trans ?_).lequiv
      exact (sum_reindex ψ (fun k : K => Θ (e k))).symm
  · left
    exact isEmpty_of_le hΦ.1 ⟨fun z => hK ⟨(ofLex z).1, ⟨(ofLex z).2⟩⟩⟩

/-- Lemma 22.14, node `b κ`: the realizer is empty or `≡` an `L_κ`-sum of nonempty realizers. -/
theorem realizes_b_cases {κ : Cardinal.{u}} {I : Type u} {T : I → Code.{u} Q} {Φ : QLO.{u} Q}
    (h : Realizes (.node (.b κ) I T) Φ) : IsEmpty Φ.carrier ∨ IsLSum κ Φ := by
  obtain ⟨hκ, Θ, hΘ, e, -, hu, hΦ⟩ := h
  let K : Set (κ.ord.ToType)ᵒᵈ := {x | Nonempty (Θ (e x)).carrier}
  let K₀ : Set κ.ord.ToType := {x | Nonempty (Θ (e (toDual x))).carrier}
  by_cases hK : K.Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := hK
    have hcof : IsCofinal K₀ := by
      intro y
      obtain ⟨b, hb, hAb⟩ := hu x₀ (toDual y)
      exact ⟨ofDual b, nonempty_of_le hAb hx₀, hb⟩
    have hT := typeLT_of_cofinal hκ K₀ hcof
    obtain ⟨ψ0⟩ := wellOrder_iso_toType K₀
    rw [hT] at ψ0
    let ψ₀ : κ.ord.ToType ≃o K₀ := ψ0.symm
    let ψ : (κ.ord.ToType)ᵒᵈ ≃o K :=
      { toFun := fun c => ⟨toDual (ψ₀ (ofDual c)).1, (ψ₀ (ofDual c)).2⟩
        invFun := fun k => toDual (ψ₀.symm ⟨ofDual k.1, k.2⟩)
        left_inv := fun c => by simp
        right_inv := fun k => by simp
        map_rel_iff' := by
          intro a b
          change (ψ₀ (ofDual b)) ≤ (ψ₀ (ofDual a)) ↔ ofDual b ≤ ofDual a
          exact ψ₀.le_iff_le }
    refine ⟨hκ, fun c => Θ (e (ψ c)), fun c => (ψ c).2, fun c => ⟨T (e (ψ c)), hΘ _⟩, ?_, ?_⟩
    · intro c c₀
      obtain ⟨b, hb, hAb⟩ := hu (ψ c) (ψ c₀)
      have hbK : b ∈ K := nonempty_of_le hAb (ψ c).2
      refine ⟨ψ.symm ⟨b, hbK⟩, ?_, ?_⟩
      · rw [ψ.symm_apply_le]
        exact hb
      · simpa using hAb
    · refine hΦ.trans ?_
      refine ((sum_restrict_index _ K (fun x hx => not_nonempty_iff.1 hx)).trans ?_).lequiv
      exact (sum_reindex ψ (fun k : K => Θ (e k))).symm
  · left
    exact isEmpty_of_le hΦ.1 ⟨fun z => hK ⟨(ofLex z).1, ⟨(ofLex z).2⟩⟩⟩

/-! ## Shuffles: Lemma 22.14 node `c α β`, and Lemma 22.15 -/

/-- The data of a `c α β`-node realizer (with the children realizing codes). -/
def IsShuffle (Φ : QLO.{u} Q) : Prop :=
  ∃ (α β : Cardinal.{u}) (I : Type u) (Θ : I → QLO.{u} Q) (M : QLO.{u} I),
    ℵ₀ < α ∧ ℵ₀ < β ∧ (∀ i, InK (Θ i)) ∧ Cls α β M.carrier ∧
    (∀ N : QLO.{u} I, Cls α β N.carrier → QLO.LEmb (fun i j => Θ i ≤ Θ j) N M) ∧
    LEquiv Φ (sum M.carrier (fun y => Θ (M.lab y)))

/-- A copy of an initial ordinal `β ≥ ℵ₀` in `L + L'` lies in `L` or (up to a final segment,
of the same type) in `L'`. -/
theorem not_emb_ord_sumLex {β : Cardinal.{u}} (hβ : ℵ₀ ≤ β) {L L' : Type u} [LinearOrder L]
    [LinearOrder L'] (h : ¬ Emb β.ord.ToType L) (h' : ¬ Emb β.ord.ToType L') :
    ¬ Emb β.ord.ToType (L ⊕ₗ L') := by
  rintro ⟨f⟩
  by_cases hr : ∃ x, ∃ c, ofLex (f x) = Sum.inr c
  · obtain ⟨x, c, hc⟩ := hr
    obtain ⟨φ⟩ := toType_ord_tail hβ x
    apply h'
    refine (Emb.ofIso φ.symm).trans (emb_of_forall_inr ((OrderEmbedding.subtype _).trans f) ?_)
    intro d
    rcases hb : ofLex (f d.1) with a | b
    · exfalso
      have := f.monotone d.2
      rw [← toLex_ofLex (f x), ← toLex_ofLex (f d.1), hc, hb] at this
      exact Sum.Lex.not_inr_le_inl this
    · exact ⟨b, hb⟩
  · apply h
    refine emb_of_forall_inl f (fun x => ?_)
    rcases hb : ofLex (f x) with a | b
    · exact ⟨a, rfl⟩
    · exact absurd ⟨x, b, hb⟩ hr

/-- `Cls α β` is closed under binary sums (`α, β ≥ ℵ₀`, not necessarily regular). -/
theorem cls_sumLex {α β : Cardinal.{u}} (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) {L L' : Type u}
    [LinearOrder L] [LinearOrder L'] (h : Cls α β L) (h' : Cls α β L') :
    Cls α β (L ⊕ₗ L') := by
  refine ⟨?_, fun e => ?_, not_emb_ord_sumLex hβ h.2.2 h'.2.2⟩
  · let C : ℕ → Set (L ⊕ₗ L') := fun n => match n with
      | 0 => {x | ∃ a, ofLex x = Sum.inl a}
      | _ + 1 => {x | ∃ b, ofLex x = Sum.inr b}
    refine LOEmb.Round14.sigmaScattered_of_cover C (fun x => ?_) (fun n => ?_)
    · rcases hx : ofLex x with a | b
      · exact ⟨0, a, hx⟩
      · exact ⟨1, b, hx⟩
    · rcases n with _ | n
      · exact h.1.of_emb (emb_of_forall_inl (OrderEmbedding.subtype _) (fun d => d.2))
      · exact h'.1.of_emb (emb_of_forall_inr (OrderEmbedding.subtype _) (fun d => d.2))
  · have e' : Emb α.ord.ToType (L'ᵒᵈ ⊕ₗ Lᵒᵈ) := (emb_dual_left.1 e).trans equi_sum_dual.1
    exact not_emb_ord_sumLex hα (fun k => h'.2.1 (emb_dual_left.2 k))
      (fun k => h.2.1 (emb_dual_left.2 k)) e'

/-- Lemma 22.14, node `c α β`: a nonempty universal shuffle contains a copy of `ℚ`. -/
theorem shuffle_rat {α β : Cardinal.{u}} (hα : ℵ₀ < α) (hβ : ℵ₀ < β) {I : Type u}
    (Θ : I → QLO.{u} Q) (M : QLO.{u} I)
    (hU : ∀ N : QLO.{u} I, Cls α β N.carrier → QLO.LEmb (fun i j => Θ i ≤ Θ j) N M)
    (hne : Nonempty (sum M.carrier (fun y => Θ (M.lab y))).carrier) :
    Emb ℚ (sum M.carrier (fun y => Θ (M.lab y))).carrier := by
  obtain ⟨z⟩ := hne
  let i₁ := M.lab (ofLex z).1
  let t₁ : (Θ i₁).carrier := (ofLex z).2
  let N : QLO.{u} I := ofLO (ULift.{u} ℚ) (fun _ => i₁)
  have hc : ∀ κ : Cardinal.{u}, ℵ₀ < κ → #(ULift.{u} ℚ) < κ := fun κ hκ =>
    lt_of_le_of_lt Cardinal.mk_le_aleph0 hκ
  have hN : Cls α β N.carrier :=
    ⟨sigmaScattered_of_countable (α := ULift.{u} ℚ), (not_emb_ord_of_mk_lt _ (hc α hα)).2,
      (not_emb_ord_of_mk_lt _ (hc β hβ)).1⟩
  obtain ⟨g, hg⟩ := hU N hN
  have hg' : ∀ q : ULift.{u} ℚ, ∃ k : (Θ i₁).carrier ↪o (Θ (M.lab (g q))).carrier,
      ∀ x, (Θ i₁).lab x ≤ (Θ (M.lab (g q))).lab (k x) := hg
  choose k _ using hg'
  refine Emb.ofStrictMono (fun q : ℚ =>
    (toLex ⟨g (ULift.up q), k (ULift.up q) t₁⟩ : (sum M.carrier (fun y => Θ (M.lab y))).carrier))
    ?_
  intro a b hab
  exact sigma_lt_of_fst_lt (g.strictMono (show ULift.up.{u} a < ULift.up.{u} b from hab))

/-- **Lemma 22.15 (repaired version with `M + M`).** A universal shuffle is (cut-)additively
indecomposable. -/
theorem shuffle_cutAI {α β : Cardinal.{u}} (hα : ℵ₀ < α) (hβ : ℵ₀ < β) {I : Type u}
    (Θ : I → QLO.{u} Q) (M : QLO.{u} I) (hM : Cls α β M.carrier)
    (hU : ∀ N : QLO.{u} I, Cls α β N.carrier → QLO.LEmb (fun i j => Θ i ≤ Θ j) N M) :
    CutAI (sum M.carrier (fun y => Θ (M.lab y))) := by
  intro D hD
  let Ψ := sum M.carrier (fun y => Θ (M.lab y))
  let M₁ : Set M.carrier :=
    {y | ∀ z ≤ y, ∀ t : (Θ (M.lab z)).carrier, (toLex ⟨z, t⟩ : Ψ.carrier) ∈ D}
  let M₂ : Set M.carrier :=
    {y | ∀ z, y ≤ z → ∀ t : (Θ (M.lab z)).carrier, (toLex ⟨z, t⟩ : Ψ.carrier) ∉ D}
  -- the order splits: `a < b` forces `a ∈ M₁` or `b ∈ M₂`
  have key : ∀ a b, a < b → a ∈ M₁ ∨ b ∈ M₂ := by
    intro a b hab
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [M₁, M₂, Set.mem_ofPred_eq] at h1 h2
    push Not at h1 h2
    obtain ⟨z, hz, t, ht⟩ := h1
    obtain ⟨z', hz', t', ht'⟩ := h2
    exact ht (hD (sigma_lt_of_fst_lt (A := fun y => (Θ (M.lab y)).carrier) (x := toLex ⟨z, t⟩)
      (y := toLex ⟨z', t'⟩) (lt_of_le_of_lt hz (lt_of_lt_of_le hab hz'))).le ht')
  -- universality applied to `M + M`
  have hN : Cls α β (QLO.add M M).carrier := cls_sumLex hα.le hβ.le hM hM
  obtain ⟨g, hg⟩ := hU (QLO.add M M) hN
  let g' : M.carrier ⊕ₗ M.carrier ↪o M.carrier := g
  have hg' : ∀ x, Θ (Sum.elim M.lab M.lab (ofLex x)) ≤ Θ (M.lab (g' x)) := hg
  let h₁ : M.carrier ↪o M.carrier := (inlEmb _ _).trans g'
  let h₂ : M.carrier ↪o M.carrier := (inrEmb _ _).trans g'
  have hl₁ : ∀ y, Θ (M.lab y) ≤ Θ (M.lab (h₁ y)) := fun y => hg' (toLex (Sum.inl y))
  have hl₂ : ∀ y, Θ (M.lab y) ≤ Θ (M.lab (h₂ y)) := fun y => hg' (toLex (Sum.inr y))
  by_cases H : ∀ y, h₁ y ∈ M₁
  · left
    exact (sum_le_sum_sub (fun y => Θ (M.lab y)) M₁ h₁ H hl₁).trans
      (sum_sub_le_restrict _ M₁ D (fun y hy t => hy y le_rfl t))
  · right
    push Not at H
    obtain ⟨y₀, hy₀⟩ := H
    have H2 : ∀ y, h₂ y ∈ M₂ := by
      intro y
      have hlt : h₁ y₀ < h₂ y := g'.strictMono (Sum.Lex.inl_lt_inr y₀ y)
      exact (key _ _ hlt).resolve_left hy₀
    exact (sum_le_sum_sub (fun y => Θ (M.lab y)) M₂ h₂ H2 hl₂).trans
      (sum_sub_le_restrict _ M₂ Dᶜ (fun y hy t => hy y le_rfl t))

theorem IsShuffle.cutAI {Φ : QLO.{u} Q} (h : IsShuffle Φ) : CutAI Φ := by
  obtain ⟨α, β, I, Θ, M, hα, hβ, -, hM, hU, hΦ⟩ := h
  exact (shuffle_cutAI hα hβ Θ M hM hU).of_lequiv hΦ.symm

/-! ## Lemma 22.14 and AI of realizers -/

/-- **Lemma 22.14.** Case analysis of a realizer of a Laver code. -/
theorem realizer_cases {T : Code.{u} Q} {Φ : QLO.{u} Q} (h : Realizes T Φ) :
    IsEmpty Φ.carrier ∨ (∃ q, LEquiv Φ (pt q)) ∨ (∃ κ, IsRSum κ Φ) ∨ (∃ κ, IsLSum κ Φ) ∨
      (IsShuffle Φ ∧ Emb ℚ Φ.carrier) := by
  cases T with
  | leaf q => exact Or.inr (Or.inl ⟨q, h⟩)
  | node t I T =>
    cases t with
    | a κ =>
      rcases realizes_a_cases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨κ, h⟩))
    | b κ =>
      rcases realizes_b_cases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨κ, h⟩)))
    | c α β =>
      obtain ⟨hα, hβ, Θ, hΘ, M, hM, hΦ, hU⟩ := h
      by_cases hne : Nonempty Φ.carrier
      · refine Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨α, β, I, Θ, M, hα, hβ, fun i => ⟨T i, hΘ i⟩, hM, hU, hΦ⟩, ?_⟩)))
        exact (shuffle_rat hα hβ Θ M hU (nonempty_of_le hΦ.1 hne)).trans (emb_of_le _ _ hΦ.2)
      · exact Or.inl (not_nonempty_iff.1 hne)

/-- Every realizer of a Laver code is (cut-)additively indecomposable (22.14 + 22.15 +
`lem:prelim:B` + `lem:prelim:SI`(c)). -/
theorem realizer_cutAI {T : Code.{u} Q} {Φ : QLO.{u} Q} (h : Realizes T Φ) : CutAI Φ := by
  rcases realizer_cases h with h | ⟨q, h⟩ | ⟨κ, h⟩ | ⟨κ, h⟩ | ⟨h, -⟩
  · exact cutAI_of_isEmpty h
  · exact (cutAI_pt q).of_lequiv h.symm
  · exact h.cutAI
  · exact h.cutAI
  · exact h.cutAI

end

end LOEmb.Round16
