import LOEmb.Round17.Regroup

/-!
# Round 17: minimal decompositions (`def:prelim:minimal`, (M0))

Index sets of decompositions are arbitrary finite linear orders `J : Type` (for `J = Fin n` this
is literally `X₁ + ⋯ + Xₙ`).

* `HasDecomp L m` : `L ≡ Σₗ j : J, Y j` with `Nat.card J = m`, every `Y j` nonempty and
  indecomposable (`CutIndec`).
* `ell L` : the least such `m` (`ℓ(x)`; exists for scattered `L` by `lav_dec`).
* `IsMinDecomp X` : `X : I → Type u` is a decomposition with no shorter decomposition of its sum.
* (M0): prefix and suffix subsums of a minimal decomposition are minimal (`IsMinDecomp.restrict_lower`,
  `IsMinDecomp.restrict_compl`); proper subsums are strictly below (`IsMinDecomp.not_emb_subsum`).
-/

universe u

namespace LOEmb.Round17

open LOEmb Laver Cardinal Order LOEmb.Round16

/-! ## Sums of sums -/

section SumFam

variable {K J : Type} [LinearOrder K] [LinearOrder J]

/-- The concatenated family on `K ⊕ₗ J`. -/
def SumFam (V : K → Type u) (W : J → Type u) (z : K ⊕ₗ J) : Type u := Sum.elim V W (ofLex z)

instance instSumFam (V : K → Type u) (W : J → Type u) [∀ k, LinearOrder (V k)]
    [∀ j, LinearOrder (W j)] (z : K ⊕ₗ J) : LinearOrder (SumFam V W z) :=
  match z with
  | Sum.inl k => (inferInstance : LinearOrder (V k))
  | Sum.inr j => (inferInstance : LinearOrder (W j))

variable (V : K → Type u) (W : J → Type u) [∀ k, LinearOrder (V k)] [∀ j, LinearOrder (W j)]

/-- `Σ_K V + Σ_J W ≅ Σ_{K + J} (V, W)`. -/
noncomputable def sumSigmaIso :
    ((Σₗ k, V k) ⊕ₗ (Σₗ j, W j)) ≃o Σₗ z : K ⊕ₗ J, SumFam V W z :=
  StrictMono.orderIsoOfSurjective
    (fun s => match s with
      | Sum.inl x => toLex (⟨toLex (Sum.inl (ofLex x).1), (ofLex x).2⟩ : Σ z : K ⊕ₗ J, SumFam V W z)
      | Sum.inr y => toLex (⟨toLex (Sum.inr (ofLex y).1), (ofLex y).2⟩ : Σ z : K ⊕ₗ J, SumFam V W z))
    (by
      rintro (x | y) (x' | y') h
      · have h2 : x < x' := Sum.Lex.inl_lt_inl_iff.1 h
        obtain ⟨k, v⟩ := x
        obtain ⟨k', v'⟩ := x'
        rcases h2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact Sigma.Lex.left _ _ (Sum.Lex.inl_lt_inl_iff.2 h3)
        · exact Sigma.Lex.right _ _ h3
      · exact Sigma.Lex.left _ _ (Sum.Lex.inl_lt_inr _ _)
      · exact absurd h (Sum.Lex.not_inr_lt_inl)
      · have h2 : y < y' := Sum.Lex.inr_lt_inr_iff.1 h
        obtain ⟨k, v⟩ := y
        obtain ⟨k', v'⟩ := y'
        rcases h2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
        · exact Sigma.Lex.left _ _ (Sum.Lex.inr_lt_inr_iff.2 h3)
        · exact Sigma.Lex.right _ _ h3)
    (by
      rintro ⟨(k | j), v⟩
      · exact ⟨toLex (Sum.inl (toLex ⟨k, v⟩)), rfl⟩
      · exact ⟨toLex (Sum.inr (toLex ⟨j, v⟩)), rfl⟩)

end SumFam

/-! ## Splitting an indexed sum at a cut of the index -/

section Split

variable {I : Type} [LinearOrder I] (X : I → Type u) [∀ i, LinearOrder (X i)]

theorem sub_sigma_lt (S : Set I) (z w : Σₗ i, X i) (hz : (ofLex z).1 ∈ S) (hw : (ofLex w).1 ∈ S)
    (h : z < w) :
    (toLex (⟨⟨(ofLex z).1, hz⟩, (ofLex z).2⟩ : Σ i : S, X i) : Σₗ i : S, X i) <
      toLex (⟨⟨(ofLex w).1, hw⟩, (ofLex w).2⟩ : Σ i : S, X i) := by
  obtain ⟨i, a⟩ := z
  obtain ⟨j, b⟩ := w
  rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
  · exact Sigma.Lex.left _ _ h3
  · exact Sigma.Lex.right _ _ h3

/-- `Σ_I X ≡ Σ_S X + Σ_{I∖S} X` for a lower set `S` of `I`. -/
theorem sigma_split_equi (S : Set I) (hS : IsLowerSet S) :
    Equi (Σₗ i, X i) ((Σₗ i : S, X i) ⊕ₗ (Σₗ i : (Sᶜ : Set I), X i)) := by
  classical
  constructor
  · refine Emb.ofStrictMono (fun z => if h : (ofLex z).1 ∈ S then
        toLex (Sum.inl (toLex (⟨⟨(ofLex z).1, h⟩, (ofLex z).2⟩ : Σ i : S, X i)))
      else toLex (Sum.inr (toLex (⟨⟨(ofLex z).1, h⟩, (ofLex z).2⟩ : Σ i : (Sᶜ : Set I), X i))))
      ?_
    intro z w hlt
    have hij : (ofLex z).1 ≤ (ofLex w).1 := sigma_fst_le_of_lt (A := X) hlt
    by_cases hi : (ofLex z).1 ∈ S <;> by_cases hj : (ofLex w).1 ∈ S
    · simp only [hi, hj, ↓reduceDIte]
      exact Sum.Lex.inl_lt_inl_iff.2 (sub_sigma_lt X S z w hi hj hlt)
    · simp only [hi, hj, ↓reduceDIte]
      exact Sum.Lex.inl_lt_inr _ _
    · exact absurd (hS hij hj) hi
    · simp only [hi, hj, ↓reduceDIte]
      exact Sum.Lex.inr_lt_inr_iff.2 (sub_sigma_lt X (Sᶜ) z w hi hj hlt)
  · refine Emb.ofStrictMono (fun s => match s with
        | Sum.inl x => toLex (⟨(ofLex x).1.1, (ofLex x).2⟩ : Σ i, X i)
        | Sum.inr y => toLex (⟨(ofLex y).1.1, (ofLex y).2⟩ : Σ i, X i)) ?_
    rintro (x | y) (x' | y') h
    · have h2 : x < x' := Sum.Lex.inl_lt_inl_iff.1 h
      obtain ⟨⟨i, hi⟩, a⟩ := x
      obtain ⟨⟨j, hj⟩, b⟩ := x'
      rcases h2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
      · exact Sigma.Lex.left _ _ h3
      · exact Sigma.Lex.right _ _ h3
    · obtain ⟨⟨i, hi⟩, a⟩ := x
      obtain ⟨⟨j, hj⟩, b⟩ := y'
      refine Sigma.Lex.left _ _ ?_
      by_contra h'
      exact hj (hS (not_lt.1 h') hi)
    · exact absurd h (Sum.Lex.not_inr_lt_inl)
    · have h2 : y < y' := Sum.Lex.inr_lt_inr_iff.1 h
      obtain ⟨⟨i, hi⟩, a⟩ := y
      obtain ⟨⟨j, hj⟩, b⟩ := y'
      rcases h2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
      · exact Sigma.Lex.left _ _ h3
      · exact Sigma.Lex.right _ _ h3

end Split

/-! ## Decompositions and `ℓ` -/

section Decomp

/-- `L` is `≡` a sum of `m` nonempty indecomposable orders (indexed by a finite linear order). -/
def HasDecomp (L : Type u) [LinearOrder L] (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : LinearOrder J), Finite J ∧ Nat.card J = m ∧
    ∃ (Y : J → Type u) (_ : ∀ j, LinearOrder (Y j)),
      Equi L (Σₗ j, Y j) ∧ ∀ j, Nonempty (Y j) ∧ CutIndec (Y j)

variable {L M : Type u} [LinearOrder L] [LinearOrder M]

theorem HasDecomp.of_equi {m : ℕ} (h : HasDecomp L m) (e : Equi L M) : HasDecomp M m := by
  obtain ⟨J, _, hJ, hc, Y, _, hY, hYi⟩ := h
  exact ⟨J, _, hJ, hc, Y, _, e.symm.trans hY, hYi⟩

theorem hasDecomp_congr {m : ℕ} (e : Equi L M) : HasDecomp L m ↔ HasDecomp M m :=
  ⟨fun h => h.of_equi e, fun h => h.of_equi e.symm⟩

/-- `HasDecomp` in the literal `Fin n` form `X₁ + ⋯ + Xₙ`. -/
theorem hasDecomp_iff_fin {m : ℕ} : HasDecomp L m ↔
    ∃ (Y : Fin m → Type u) (_ : ∀ j, LinearOrder (Y j)),
      Equi L (Σₗ j, Y j) ∧ ∀ j, Nonempty (Y j) ∧ CutIndec (Y j) := by
  constructor
  · rintro ⟨J, _, hJ, hc, Y, _, hY, hYi⟩
    have : Fintype J := Fintype.ofFinite J
    have hcard : Fintype.card J = m := by rw [← Nat.card_eq_fintype_card, hc]
    let g : Fin m ≃o J := (Fintype.orderIsoFinOfCardEq J hcard)
    refine ⟨fun i => Y (g i), fun i => inferInstance, hY.trans ⟨?_, ?_⟩, fun i => hYi _⟩
    · have := emb_sigma_reindex (A := fun i : Fin m => Y (g i)) g.symm.toOrderEmbedding
      refine (Emb.sigma (B := fun j => Y (g (g.symm j))) fun j => ?_).trans this
      rw [g.apply_symm_apply]
    · exact emb_sigma_reindex (A := Y) g.toOrderEmbedding
  · rintro ⟨Y, _, hY, hYi⟩
    exact ⟨Fin m, inferInstance, inferInstance, Nat.card_eq_fintype_card.trans (Fintype.card_fin m),
      Y, _, hY, hYi⟩

/-- `thm:prelim:laver-dec`(a) (Round 16 `lav_dec`): every scattered order has a decomposition. -/
theorem exists_hasDecomp (hs : Scattered L) : ∃ m, HasDecomp L m := by
  obtain ⟨n, X, inst, e, hX⟩ := lav_dec L (Laver.Scattered.sigmaScattered hs)
  exact ⟨n, hasDecomp_iff_fin.2 ⟨X, inst, e, fun i => ⟨(hX i).1, (hX i).2.1⟩⟩⟩

open Classical in
/-- `ℓ(L)`: the least length of a decomposition of `L` into indecomposables (`0` if there is
none, which for scattered `L` never happens). -/
noncomputable def ell (L : Type u) [LinearOrder L] : ℕ :=
  if h : ∃ m, HasDecomp L m then Nat.find h else 0

theorem hasDecomp_ell (hs : Scattered L) : HasDecomp L (ell L) := by
  classical
  have h := exists_hasDecomp hs
  rw [ell, dif_pos h]
  exact Nat.find_spec h

theorem ell_le {m : ℕ} (h : HasDecomp L m) : ell L ≤ m := by
  classical
  have h' : ∃ m, HasDecomp L m := ⟨m, h⟩
  rw [ell, dif_pos h']
  exact Nat.find_min' h' h

theorem not_hasDecomp_of_lt_ell {m : ℕ} (h : m < ell L) : ¬ HasDecomp L m :=
  fun h' => absurd (ell_le h') (not_le.2 h)

/-- `ℓ` is an invariant of the `≡`-class. -/
theorem ell_congr (e : Equi L M) : ell L = ell M := by
  classical
  unfold ell
  have hiff : ∀ m, HasDecomp L m ↔ HasDecomp M m := fun m => hasDecomp_congr e
  by_cases h : ∃ m, HasDecomp L m
  · have h' : ∃ m, HasDecomp M m := let ⟨m, hm⟩ := h; ⟨m, (hiff m).1 hm⟩
    rw [dif_pos h, dif_pos h']
    exact le_antisymm (Nat.find_mono fun m => (hiff m).2) (Nat.find_mono fun m => (hiff m).1)
  · have h' : ¬ ∃ m, HasDecomp M m := fun ⟨m, hm⟩ => h ⟨m, (hiff m).2 hm⟩
    rw [dif_neg h, dif_neg h']

theorem hasDecomp_zero_iff : HasDecomp L 0 ↔ IsEmpty L := by
  constructor
  · rintro ⟨J, _, hJ, hc, Y, _, hY, -⟩
    have : IsEmpty J := (Nat.card_eq_zero.1 hc).resolve_right (not_infinite_iff_finite.2 hJ)
    obtain ⟨f⟩ := hY.1
    exact ⟨fun x => isEmptyElim (ofLex (f x)).1⟩
  · intro h
    have : IsEmpty (Σₗ _ : Fin 0, ULift.{u} Unit) := ⟨fun z => (ofLex z).1.elim0⟩
    exact hasDecomp_iff_fin.2 ⟨fun _ => ULift.{u} Unit, fun _ => inferInstance,
      ⟨Emb.of_isEmpty, Emb.of_isEmpty⟩, fun i => i.elim0⟩

theorem ell_eq_zero_iff (hs : Scattered L) : ell L = 0 ↔ IsEmpty L := by
  constructor
  · intro h
    have := hasDecomp_ell hs
    rw [h] at this
    exact hasDecomp_zero_iff.1 this
  · intro h
    exact Nat.le_zero.1 (ell_le (hasDecomp_zero_iff.2 h))

/-! ### Concatenation -/

theorem HasDecomp.sum {a b : ℕ} (hL : HasDecomp L a) (hM : HasDecomp M b) :
    HasDecomp (L ⊕ₗ M) (a + b) := by
  obtain ⟨K, _, hK, hc, V, _, hV, hVi⟩ := hL
  obtain ⟨J, _, hJ, hc', W, _, hW, hWi⟩ := hM
  refine ⟨K ⊕ₗ J, inferInstance, ?_, ?_, SumFam V W, inferInstance, ?_, ?_⟩
  · exact (inferInstance : Finite (K ⊕ J))
  · rw [← hc, ← hc']
    exact Nat.card_sum
  · exact (hV.sum hW).trans (Equi.ofIso (sumSigmaIso V W))
  · rintro (k | j)
    · exact hVi k
    · exact hWi j

end Decomp

/-! ## Minimal decompositions -/

section Minimal

variable {I : Type} [LinearOrder I] [Finite I]

/-- `def:prelim:minimal`: `Σₗ i, X i` is a *minimal decomposition*: every `X i` is nonempty and
indecomposable, and the sum has no decomposition into fewer than `|I|` indecomposables. -/
def IsMinDecomp (X : I → Type u) [∀ i, LinearOrder (X i)] : Prop :=
  (∀ i, Nonempty (X i) ∧ CutIndec (X i)) ∧ ∀ m < Nat.card I, ¬ HasDecomp (Σₗ i, X i) m

variable {X : I → Type u} [∀ i, LinearOrder (X i)]

theorem IsMinDecomp.hasDecomp (h : IsMinDecomp X) : HasDecomp (Σₗ i, X i) (Nat.card I) :=
  ⟨I, inferInstance, inferInstance, rfl, X, inferInstance, Equi.refl _, h.1⟩

/-- A decomposition is minimal iff its length is `ℓ` of its sum. -/
theorem isMinDecomp_iff_ell (hX : ∀ i, Nonempty (X i) ∧ CutIndec (X i)) :
    IsMinDecomp X ↔ ell (Σₗ i, X i) = Nat.card I := by
  have hD : HasDecomp (Σₗ i, X i) (Nat.card I) :=
    ⟨I, inferInstance, inferInstance, rfl, X, inferInstance, Equi.refl _, hX⟩
  constructor
  · intro h
    refine le_antisymm (ell_le hD) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hs : ∃ m, HasDecomp (Σₗ i, X i) m := ⟨_, hD⟩
    exact h.2 _ hlt (by
      classical
      have := Nat.find_spec hs
      unfold ell at hlt ⊢
      rw [dif_pos hs] at hlt ⊢
      exact this)
  · intro h
    exact ⟨hX, fun m hm hm' => absurd (ell_le hm') (by rw [h]; exact not_le.2 hm)⟩

/-- Existence of minimal decompositions (relative to `lav_dec`): every scattered `L` is `≡` a
minimal decomposition `X₁ + ⋯ + X_{ℓ(L)}`. -/
theorem exists_minDecomp {L : Type u} [LinearOrder L] (hs : Scattered L) :
    ∃ (X : Fin (ell L) → Type u) (_ : ∀ i, LinearOrder (X i)),
      Equi L (Σₗ i, X i) ∧ IsMinDecomp X := by
  obtain ⟨X, inst, e, hX⟩ := hasDecomp_iff_fin.1 (hasDecomp_ell hs)
  refine ⟨X, inst, e, hX, fun m hm hD => ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hm
  exact not_hasDecomp_of_lt_ell hm (hD.of_equi e.symm)

/-- Replacing every component by an `≡` order keeps a decomposition minimal (the components stay
nonempty and indecomposable, and the sum stays in the same `≡`-class). -/
theorem IsMinDecomp.of_equi_components (h : IsMinDecomp X) {Y : I → Type u}
    [∀ i, LinearOrder (Y i)] (e : ∀ i, Equi (X i) (Y i)) : IsMinDecomp Y := by
  have hs : Equi (Σₗ i, X i) (Σₗ i, Y i) :=
    ⟨Emb.sigma fun i => (e i).1, Emb.sigma fun i => (e i).2⟩
  refine ⟨fun i => ?_, fun m hm hD => h.2 m hm (hD.of_equi hs.symm)⟩
  obtain ⟨hne, hc⟩ := h.1 i
  exact ⟨(e i).1.nonempty, hc.of_equi (e i)⟩

/-- (M0), second part: a sub-sum over a proper subset `T ⊊ I` is strictly below. -/
theorem IsMinDecomp.not_emb_subsum (h : IsMinDecomp X) (T : Set I) (hT : T ≠ Set.univ) :
    ¬ Emb (Σₗ i, X i) (Σₗ i : T, X i) := by
  intro hemb
  have hle : Emb (Σₗ i : T, X i) (Σₗ i, X i) :=
    emb_sigma_reindex (A := X) (OrderEmbedding.subtype (fun i => i ∈ T))
  have hD : HasDecomp (Σₗ i, X i) (Nat.card T) :=
    ⟨T, inferInstance, inferInstance, rfl, fun i => X i, inferInstance, ⟨hemb, hle⟩,
      fun i => h.1 i⟩
  apply h.2 _ _ hD
  obtain ⟨i, hi⟩ : ∃ i, i ∉ T := by
    by_contra hc
    push Not at hc
    exact hT (Set.eq_univ_of_forall hc)
  have : Fintype I := Fintype.ofFinite I
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
    ⟨i, Finset.mem_univ _, by simpa using hi⟩)

/-- Consequence of (M0): no proper sub-sum is `≡` to the whole. -/
theorem IsMinDecomp.subsum_lt (h : IsMinDecomp X) (T : Set I) (hT : T ≠ Set.univ) :
    Emb (Σₗ i : T, X i) (Σₗ i, X i) ∧ ¬ Emb (Σₗ i, X i) (Σₗ i : T, X i) :=
  ⟨emb_sigma_reindex (A := X) (OrderEmbedding.subtype (fun i => i ∈ T)), h.not_emb_subsum T hT⟩

private theorem card_split (S : Set I) : Nat.card S + Nat.card (Sᶜ : Set I) = Nat.card I := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]

/-- (M0), first part, initial segments: the sub-sum over a lower set `S` of the index is a
minimal decomposition. -/
theorem IsMinDecomp.restrict_lower (h : IsMinDecomp X) (S : Set I) (hS : IsLowerSet S) :
    IsMinDecomp (fun i : S => X i) := by
  refine ⟨fun i => h.1 i, fun m hm hD => ?_⟩
  have hc : HasDecomp (Σₗ i : (Sᶜ : Set I), X i) (Nat.card (Sᶜ : Set I)) :=
    ⟨(Sᶜ : Set I), inferInstance, inferInstance, rfl, fun i => X i, inferInstance, Equi.refl _,
      fun i => h.1 i⟩
  have := (hD.sum hc).of_equi (sigma_split_equi X S hS).symm
  refine h.2 _ ?_ this
  rw [← card_split S]
  omega

/-- (M0), first part, final segments: the sub-sum over the complement of a lower set is a
minimal decomposition. -/
theorem IsMinDecomp.restrict_compl (h : IsMinDecomp X) (S : Set I) (hS : IsLowerSet S) :
    IsMinDecomp (fun i : (Sᶜ : Set I) => X i) := by
  refine ⟨fun i => h.1 i, fun m hm hD => ?_⟩
  have hc : HasDecomp (Σₗ i : S, X i) (Nat.card S) :=
    ⟨S, inferInstance, inferInstance, rfl, fun i => X i, inferInstance, Equi.refl _,
      fun i => h.1 i⟩
  have := (hc.sum hD).of_equi (sigma_split_equi X S hS).symm
  refine h.2 _ ?_ this
  rw [← card_split S]
  omega

/-- Minimality is invariant under reindexing along an order isomorphism. -/
theorem IsMinDecomp.reindex {I' : Type} [LinearOrder I'] [Finite I'] (h : IsMinDecomp X)
    (g : I' ≃o I) : IsMinDecomp (fun i' => X (g i')) := by
  have he : Equi (Σₗ i', X (g i')) (Σₗ i, X i) := by
    refine ⟨emb_sigma_reindex (A := X) g.toOrderEmbedding, ?_⟩
    have := emb_sigma_reindex (A := fun i' : I' => X (g i')) g.symm.toOrderEmbedding
    refine (Emb.sigma (B := fun j => X (g (g.symm j))) fun j => ?_).trans this
    rw [g.apply_symm_apply]
  refine ⟨fun i' => h.1 (g i'), fun m hm hD => h.2 m ?_ (hD.of_equi he)⟩
  rwa [← Nat.card_congr g.toEquiv]

/-- (M0), first part: every contiguous sub-sum `X_a + ⋯ + X_b` of a minimal decomposition is a
minimal decomposition. -/
theorem IsMinDecomp.restrict_Icc (h : IsMinDecomp X) (a b : I) :
    IsMinDecomp (fun i : Set.Icc a b => X i) := by
  have h1 := h.restrict_compl (Set.Iio a) (fun _ _ hle hy => lt_of_le_of_lt hle hy)
  let S2 : Set ((Set.Iio a)ᶜ : Set I) := {j | j.1 ≤ b}
  have h2 := h1.restrict_lower S2 (fun _ _ hle hy => le_trans hle hy)
  let g : Set.Icc a b ≃o S2 :=
    { toFun := fun i => ⟨⟨i.1, not_lt.2 i.2.1⟩, i.2.2⟩
      invFun := fun j => ⟨j.1.1, not_lt.1 j.1.2, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact h2.reindex g

end Minimal

/-! ## Minimal decompositions with regrouped components -/

section Regrouped

/-- A finite nonempty indecomposable order has one point (`prop:prelim:labels`, proof of (1);
no Laver). -/
theorem subsingleton_of_finite_cutIndec {Y : Type u} [LinearOrder Y] [Finite Y]
    (hY : CutIndec Y) : Subsingleton Y := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  have : Nonempty Y := inferInstance
  obtain ⟨m, hm⟩ : ∃ m : Y, ∀ y, y ≤ m := by
    have : Fintype Y := Fintype.ofFinite Y
    exact ⟨Finset.univ.max' Finset.univ_nonempty, fun y => Finset.le_max' _ _ (Finset.mem_univ _)⟩
  rcases hY (Set.Iio m) (fun _ _ hle hy => lt_of_le_of_lt hle hy) with h | h
  · have h1 : Nat.card Y ≤ Nat.card (Set.Iio m) := Nat.card_le_card_of_injective _ h.some.injective
    have h2 : Nat.card (Set.Iio m) < Nat.card Y :=
      Finite.card_subtype_lt (p := fun y => y < m) (x := m) (lt_irrefl m)
    omega
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    apply hab
    apply h.some.injective
    apply Subtype.ext
    have ha := (h.some a).2
    have hb := (h.some b).2
    simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt] at ha hb
    exact (le_antisymm (hm _) ha).trans (le_antisymm (hm _) hb).symm

/-- `def:prelim:minimal` with `lem:prelim:regroup`: every scattered `L` is `≡` a minimal
decomposition `X₁ + ⋯ + X_{ℓ(L)}` each of whose components is a singleton or is `≡` an
`R_κ`- or `L_κ`-sum in strong form whose blocks are finite sums of indecomposables (`κ`
infinite regular). By `IsMinDecomp.of_equi_components`, the infinite components may then be
replaced by these literal sums without losing minimality. -/
theorem exists_minDecomp_regrouped {L : Type u} [LinearOrder L] (hs : Scattered L) :
    ∃ (X : Fin (ell L) → Type u) (_ : ∀ i, LinearOrder (X i)),
      Equi L (Σₗ i, X i) ∧ IsMinDecomp X ∧ ∀ i, Subsingleton (X i) ∨
        ∃ κ : Cardinal.{u}, κ.IsRegular ∧ (RRegroup κ (X i) ∨ LRegroup κ (X i)) := by
  obtain ⟨X, inst, e, hX⟩ := exists_minDecomp hs
  refine ⟨X, inst, e, hX, fun i => ?_⟩
  have hsi : Scattered (X i) := hs.of_emb ((emb_block (A := X) i).trans e.2)
  by_cases hfin : Finite (X i)
  · exact Or.inl (subsingleton_of_finite_cutIndec (hX.1 i).2)
  · rw [not_finite_iff_infinite] at hfin
    exact Or.inr (regroup_indec hsi (hX.1 i).2)

end Regrouped

/-! ## Lemma D (`lem:prelim:D`, first part; ZFC) -/

section LemmaD

variable {I : Type} [LinearOrder I] (X : I → Type u) [∀ i, LinearOrder (X i)]

/-- The blocks of the reduction `x_{l ← W} = X₁ + ⋯ + X_{l-1} + W + X_{l+1} + ⋯` as subsets:
all of `X i` for `i ≠ l`, and `W ⊆ X l` at `l`. -/
def redSet (l : I) (W : Set (X l)) (i : I) : Set (X i) :=
  {x | ∀ h : i = l, cast (congrArg X h) x ∈ W}

theorem redSet_self (l : I) (W : Set (X l)) : redSet X l W l = W := by
  ext x
  exact ⟨fun h => h rfl, fun h h' => h⟩

theorem redSet_of_ne {l i : I} (W : Set (X l)) (h : i ≠ l) : redSet X l W i = Set.univ := by
  ext x
  exact ⟨fun _ => trivial, fun _ h' => absurd h' h⟩

/-- **Lemma D** (ZFC). If `Z ↪ x = Σ_I X` but `x ⋠ Z`, then for some `l` there is `W ⊆ X l` with
`X l ⋠ W` (so `W <_emb X l`) such that `Z` embeds in the reduction `x_{l←W}`. -/
theorem lemma_D {Z : Type u} [LinearOrder Z] (hZ : Emb Z (Σₗ i, X i))
    (hnot : ¬ Emb (Σₗ i, X i) Z) :
    ∃ (l : I) (W : Set (X l)), ¬ Emb (X l) W ∧ Emb Z (Σₗ i, redSet X l W i) := by
  classical
  obtain ⟨f⟩ := hZ
  let F : ∀ l, Set (X l) := fun l => {x | toLex (⟨l, x⟩ : Σ i, X i) ∈ Set.range f}
  have hex : ∃ l, ¬ Emb (X l) (F l) := by
    by_contra hall
    push Not at hall
    apply hnot
    refine (Emb.sigma fun l => hall l).trans ?_
    refine Emb.ofStrictMono (fun w => Classical.choose (ofLex w).2.2) ?_
    rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ h
    have ka := Classical.choose_spec ha
    have kb := Classical.choose_spec hb
    apply f.lt_iff_lt.1
    change f (Classical.choose ha) < f (Classical.choose hb)
    rw [ka, kb]
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · exact Sigma.Lex.left _ _ h3
    · exact Sigma.Lex.right _ _ h3
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, F l, hl, ?_⟩
  have e1 : Emb Z (Set.range f) :=
    Emb.ofStrictMono (fun z => (⟨f z, z, rfl⟩ : Set.range f)) (fun _ _ h => f.strictMono h)
  have e2 : Emb (Set.range f) (Σₗ i, F i) := by
    refine Emb.ofStrictMono (fun w => toLex (⟨(ofLex w.1).1, ⟨(ofLex w.1).2, w.2⟩⟩ :
      Σ i, F i)) ?_
    rintro ⟨⟨i, a⟩, hw⟩ ⟨⟨j, b⟩, hw'⟩ h
    change (toLex ⟨i, a⟩ : Σₗ i, X i) < toLex ⟨j, b⟩ at h
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · exact Sigma.Lex.left _ _ h3
    · refine Sigma.Lex.right _ _ ?_
      exact h3
  have e3 : Emb (Σₗ i, F i) (Σₗ i, redSet X l (F l) i) := by
    refine Emb.sigma fun i => Emb.ofStrictMono (fun x => ⟨x.1, fun h => ?_⟩) (fun _ _ h => h)
    subst h
    exact x.2
  exact e1.trans (e2.trans e3)

/-- The reduction is below `x`. -/
theorem emb_red (l : I) (W : Set (X l)) : Emb (Σₗ i, redSet X l W i) (Σₗ i, X i) :=
  Emb.sigma fun i => Emb.ofStrictMono (fun x => x.1) (fun _ _ h => h)

end LemmaD

end LOEmb.Round17
