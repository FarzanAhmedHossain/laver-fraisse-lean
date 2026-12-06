import LOEmb.Basic

/-!
# Round 19: generalized cap (25.28) and generalized spacer join (25.29), abstractly

`W` plays the role of the additively indecomposable ordinal `θ = ω^δ` (`δ ≥ 1`):
a nonempty well-order without maximum satisfying
* (I2) `TailEmb W`: `W` embeds in every final segment `Ici w`.
(I1) is not needed in embedding form; (I3) is replaced by the fact that `Wᵒᵈ` does not
embed in `W` (an infinite order cannot be well-founded in both directions).
The side condition "x is not `cf θ`-cofinal" of 25.28 is used in the form
`NoCofMap X W`: every monotone map `X → W` is bounded.  (If `X` has a greatest element
this holds, `noCofMap_of_top`.)
-/

open Set LOEmb Sum

universe u v w

namespace R19Cap

/-- (I2): `W` embeds in each of its final segments `Ici w`. -/
def TailEmb (W : Type u) [LinearOrder W] : Prop := ∀ w : W, Emb W (Ici w)

/-- The side condition of 25.28 in map form: every monotone map `X → W` is bounded. -/
def NoCofMap (X : Type v) [LinearOrder X] (W : Type u) [LinearOrder W] : Prop :=
  ∀ β : X → W, Monotone β → ∃ w, ∀ p, β p < w

section Split

variable {V : Type u} {L : Type v} {R : Type w} [LinearOrder V] [LinearOrder L]
  [LinearOrder R]

/-- An embedding into `L + R`: either everything goes left, or a whole final segment goes
right. -/
theorem split_upper (g : V ↪o L ⊕ₗ R) :
    (∀ v, ∃ l, ofLex (g v) = inl l) ∨ ∃ v0, ∀ v, v0 ≤ v → ∃ r, ofLex (g v) = inr r := by
  by_cases h : ∃ v0 r, ofLex (g v0) = inr r
  · obtain ⟨v0, r, hr⟩ := h
    refine Or.inr ⟨v0, fun v hv => ?_⟩
    rcases hb : ofLex (g v) with l | r'
    · exfalso
      have := g.monotone hv
      rw [← toLex_ofLex (g v0), ← toLex_ofLex (g v), hr, hb] at this
      exact Lex.not_inr_le_inl this
    · exact ⟨r', rfl⟩
  · push Not at h
    refine Or.inl fun v => ?_
    rcases hb : ofLex (g v) with l | r
    · exact ⟨l, rfl⟩
    · exact absurd hb (h v r)

/-- Mirror of `split_upper`. -/
theorem split_lower (g : V ↪o L ⊕ₗ R) :
    (∀ v, ∃ r, ofLex (g v) = inr r) ∨ ∃ v0, ∀ v, v ≤ v0 → ∃ l, ofLex (g v) = inl l := by
  by_cases h : ∃ v0 l, ofLex (g v0) = inl l
  · obtain ⟨v0, l, hl⟩ := h
    refine Or.inr ⟨v0, fun v hv => ?_⟩
    rcases hb : ofLex (g v) with l' | r
    · exact ⟨l', rfl⟩
    · exfalso
      have := g.monotone hv
      rw [← toLex_ofLex (g v0), ← toLex_ofLex (g v), hl, hb] at this
      exact Lex.not_inr_le_inl this
  · push Not at h
    refine Or.inl fun v => ?_
    rcases hb : ofLex (g v) with l | r
    · exact absurd hb (h v l)
    · exact ⟨r, rfl⟩

/-- Embedding of a set all of whose points go right. -/
theorem emb_right_of {S : Set V} (g : V ↪o L ⊕ₗ R) (h : ∀ v ∈ S, ∃ r, ofLex (g v) = inr r) :
    Emb S R := by
  choose k hk using fun v : S => h v.1 v.2
  refine ⟨OrderEmbedding.ofStrictMono k fun a b hab => ?_⟩
  have := g.strictMono (show a.1 < b.1 from hab)
  rw [← toLex_ofLex (g a), ← toLex_ofLex (g b), hk a, hk b] at this
  exact Lex.inr_lt_inr_iff.1 this

/-- Embedding of a set all of whose points go left. -/
theorem emb_left_of {S : Set V} (g : V ↪o L ⊕ₗ R) (h : ∀ v ∈ S, ∃ l, ofLex (g v) = inl l) :
    Emb S L := by
  choose k hk using fun v : S => h v.1 v.2
  refine ⟨OrderEmbedding.ofStrictMono k fun a b hab => ?_⟩
  have := g.strictMono (show a.1 < b.1 from hab)
  rw [← toLex_ofLex (g a), ← toLex_ofLex (g b), hk a, hk b] at this
  exact Lex.inl_lt_inl_iff.1 this

end Split

section WellOrder

variable {W : Type u} [LinearOrder W]

theorem emb_univ {α : Type v} [LinearOrder α] : Emb α (univ : Set α) :=
  ⟨OrderEmbedding.ofStrictMono (fun a => ⟨a, trivial⟩) fun _ _ h => h⟩

/-- Indecomposability of `θ` (from (I2)): `θ ≤ L + R` implies `θ ≤ L` or `θ ≤ R`. -/
theorem tail_split (hT : TailEmb W) {L : Type v} {R : Type w} [LinearOrder L]
    [LinearOrder R] (h : Emb W (L ⊕ₗ R)) : Emb W L ∨ Emb W R := by
  obtain ⟨g⟩ := h
  rcases split_upper g with h1 | ⟨v0, h2⟩
  · exact Or.inl (emb_univ.trans (emb_left_of g fun v _ => h1 v))
  · exact Or.inr ((hT v0).trans (emb_right_of g fun v hv => h2 v hv))

/-- `θ*` embeds in each of its initial segments. -/
theorem dual_head_emb (hT : TailEmb W) (v0 : Wᵒᵈ) : Emb Wᵒᵈ (Iic v0) := by
  obtain ⟨t⟩ := hT (OrderDual.ofDual v0)
  refine ⟨OrderEmbedding.ofStrictMono
    (fun v => ⟨OrderDual.toDual (t (OrderDual.ofDual v)).1, (t (OrderDual.ofDual v)).2⟩)
    fun a b hab => ?_⟩
  show OrderDual.toDual (t (OrderDual.ofDual a)).1 < OrderDual.toDual (t (OrderDual.ofDual b)).1
  exact OrderDual.toDual_lt_toDual.2 (t.lt_iff_lt.2 hab)

/-- Indecomposability of `θ*`. -/
theorem dual_split (hT : TailEmb W) {L : Type v} {R : Type w} [LinearOrder L]
    [LinearOrder R] (h : Emb Wᵒᵈ (L ⊕ₗ R)) : Emb Wᵒᵈ L ∨ Emb Wᵒᵈ R := by
  obtain ⟨g⟩ := h
  rcases split_lower g with h1 | ⟨v0, h2⟩
  · exact Or.inr (emb_univ.trans (emb_right_of g fun v _ => h1 v))
  · exact Or.inl ((dual_head_emb hT v0).trans (emb_left_of g fun v hv => h2 v hv))

/-- A well-order does not embed in a proper initial segment `Iio ξ`. -/
theorem not_emb_Iio [WellFoundedLT W] (ξ : W) : ¬ Emb W (Iio ξ) := by
  rintro ⟨g⟩
  have hs : StrictMono (fun w => (g w : W)) := fun a b h => g.lt_iff_lt.2 h
  exact absurd (hs.le_apply (x := ξ)) (not_le.2 (g ξ).2)

/-- (I3) in embedding form: `θ*` does not embed in `θ` (`θ` infinite). -/
theorem not_emb_dual [WellFoundedLT W] [NoMaxOrder W] [Nonempty W] : ¬ Emb Wᵒᵈ W := by
  rintro ⟨g⟩
  have : WellFoundedLT Wᵒᵈ := g.strictMono.wellFoundedLT
  have : WellFoundedGT W := this
  have : Finite W := Finite.of_wellFoundedLT_of_wellFoundedGT W
  have : Infinite W := NoMaxOrder.infinite
  exact not_finite W

theorem not_emb_into_dual [WellFoundedLT W] [NoMaxOrder W] [Nonempty W] : ¬ Emb W Wᵒᵈ :=
  fun h => not_emb_dual (emb_dual_left.2 h)

/-- Sanity check (non-vacuity, `θ = ω`): `ℕ` satisfies (I2). -/
theorem tailEmb_nat : TailEmb ℕ := fun w =>
  ⟨OrderEmbedding.ofStrictMono (fun m => (⟨w + m, Nat.le_add_right w m⟩ : Ici w))
    fun _ _ h => Subtype.mk_lt_mk.2 (Nat.add_lt_add_left h w)⟩

end WellOrder

/-! ## Lemma 25.28 (generalized cap) -/

section Cap

variable {W : Type u} [LinearOrder W] {X : Type u} [LinearOrder X]

/-- If `X` has a greatest element, the side condition `NoCofMap X W` holds. -/
theorem noCofMap_of_top [NoMaxOrder W] {top : X} (htop : ∀ p, p ≤ top) : NoCofMap X W := by
  intro β hβ
  obtain ⟨w, hw⟩ := exists_gt (β top)
  exact ⟨w, fun p => (hβ (htop p)).trans_lt hw⟩

/-- **25.28, membership**: if `θ ≰ x`, then `θ + 1 ≰ x + θ`. -/
theorem cap_mem [WellFoundedLT W] (hT : TailEmb W) (hX : ¬ Emb W X) :
    ¬ Emb (W ⊕ₗ PUnit.{u + 1}) (X ⊕ₗ W) := by
  rintro ⟨f⟩
  let g : W ↪o X ⊕ₗ W := (inlEmb W PUnit.{u + 1}).trans f
  have hlt : ∀ w, g w < f (toLex (inr PUnit.unit)) := fun w =>
    f.lt_iff_lt.2 (Lex.inl_lt_inr _ _)
  rcases hp : ofLex (f (toLex (inr PUnit.unit))) with x0 | ξ
  · -- the top point lies in `x`: then all of `θ` lies in `x`
    refine hX (emb_univ.trans (emb_left_of g fun w _ => ?_))
    have := hlt w
    rw [← toLex_ofLex (f _), hp] at this
    rcases hb : ofLex (g w) with l | r
    · exact ⟨l, rfl⟩
    · rw [← toLex_ofLex (g w), hb] at this
      exact absurd this Lex.not_inr_lt_inl
  · rcases split_upper g with h1 | ⟨v0, h2⟩
    · exact hX (emb_univ.trans (emb_left_of g fun v _ => h1 v))
    · -- a final segment of `θ` lies below `ξ` in the `θ`-part
      refine not_emb_Iio ξ ((hT v0).trans ?_)
      choose! k hk using h2
      refine ⟨OrderEmbedding.ofStrictMono (fun v : Ici v0 => (⟨k v.1, ?_⟩ : Iio ξ))
        fun a b hab => ?_⟩
      · have := hlt v.1
        rw [← toLex_ofLex (f _), hp, ← toLex_ofLex (g v.1), hk v.1 v.2] at this
        exact Lex.inr_lt_inr_iff.1 this
      · have := g.strictMono (show a.1 < b.1 from hab)
        rw [← toLex_ofLex (g a.1), ← toLex_ofLex (g b.1), hk a.1 a.2, hk b.1 b.2] at this
        exact Subtype.mk_lt_mk.2 (Lex.inr_lt_inr_iff.1 this)

/-- **25.28, minimality**: if `z` contains copies of `x` and of `θ` but not of `θ + 1`, and
every monotone map `x → θ` is bounded, then `x + θ ≤ z`. -/
theorem cap_min [WellFoundedLT W] [NoMaxOrder W] (hT : TailEmb W) (hcof : NoCofMap X W)
    {Z : Type v} [LinearOrder Z] (i : X ↪o Z) (k : W ↪o Z)
    (h1 : ¬ Emb (W ⊕ₗ PUnit.{u + 1}) Z) : Emb (X ⊕ₗ W) Z := by
  have hex : ∀ p, ∃ w, i p < k w := by
    intro p
    by_contra hn
    push Not at hn
    refine h1 ⟨OrderEmbedding.ofStrictMono (fun s => match ofLex s with
      | inl w => k w
      | inr _ => i p) ?_⟩
    rintro (a | _) (b | _) hab
    · exact k.lt_iff_lt.2 (Lex.inl_lt_inl_iff.1 hab)
    · obtain ⟨a', ha'⟩ := exists_gt a
      exact (k.lt_iff_lt.2 ha').trans_le (hn a')
    · exact absurd hab Lex.not_inr_lt_inl
    · exact absurd hab (lt_irrefl _)
  let β : X → W := fun p => wellFounded_lt.min {w | i p < k w} (hex p)
  have hβmem : ∀ p, i p < k (β p) := fun p => wellFounded_lt.min_mem {w | i p < k w} (hex p)
  have hβ : Monotone β := by
    intro p p' hpp
    exact not_lt.1 (wellFounded_lt.not_lt_min {w | i p < k w}
      (x := β p') ((i.monotone hpp).trans_lt (hβmem p')))
  obtain ⟨wst, hwst⟩ := hcof β hβ
  obtain ⟨t⟩ := hT wst
  refine ⟨OrderEmbedding.ofStrictMono (fun s => match ofLex s with
    | inl p => i p
    | inr w => k (t w)) ?_⟩
  rintro (a | a) (b | b) hab
  · exact i.lt_iff_lt.2 (Lex.inl_lt_inl_iff.1 hab)
  · exact (hβmem a).trans (k.lt_iff_lt.2 ((hwst a).trans_le (t b).2))
  · exact absurd hab Lex.not_inr_lt_inl
  · exact k.lt_iff_lt.2 (t.lt_iff_lt.2 (Lex.inr_lt_inr_iff.1 hab))

/-- **Lemma 25.28 (generalized cap), combined.**  Under `θ ≰ x` and the side condition,
`x + θ` belongs to `C(x,θ) = {z : x ≤ z, θ ≤ z, θ+1 ≰ z}` and embeds in every member. -/
theorem cap_isLeast [WellFoundedLT W] [NoMaxOrder W] (hT : TailEmb W) (hX : ¬ Emb W X)
    (hcof : NoCofMap X W) :
    (Emb X (X ⊕ₗ W) ∧ Emb W (X ⊕ₗ W) ∧ ¬ Emb (W ⊕ₗ PUnit.{u + 1}) (X ⊕ₗ W)) ∧
    ∀ (Z : Type u) [LinearOrder Z], Emb X Z → Emb W Z → ¬ Emb (W ⊕ₗ PUnit.{u + 1}) Z →
      Emb (X ⊕ₗ W) Z :=
  ⟨⟨emb_sum_left, emb_sum_right, cap_mem hT hX⟩,
    fun _ _ ⟨i⟩ ⟨k⟩ h1 => cap_min hT hcof i k h1⟩

end Cap

/-! ## Lemma 25.29 (generalized spacer join) -/

section Join

variable {W : Type u} [LinearOrder W]

/-- `θ`-admissibility: neither `θ` nor `θ*` embeds. -/
def Adm (W : Type u) [LinearOrder W] (c : Type v) [LinearOrder c] : Prop :=
  ¬ Emb W c ∧ ¬ Emb Wᵒᵈ c

/-- **25.29, membership**: for `θ`-admissible `c, y`, `θ* + θ ≰ (c + θ) + (θ* + y)`. -/
theorem join_mem [WellFoundedLT W] [NoMaxOrder W] [Nonempty W] (hT : TailEmb W)
    {c y : Type u} [LinearOrder c] [LinearOrder y] (hc : Adm W c) (hy : Adm W y) :
    ¬ Emb (Wᵒᵈ ⊕ₗ W) ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y)) := by
  rintro ⟨f⟩
  obtain ⟨w0⟩ := ‹Nonempty W›
  let k0 := f (toLex (inr w0))
  rcases hk : ofLex k0 with l0 | r0
  · -- the `θ*`-copy lies in `c + θ`
    let g : Wᵒᵈ ↪o (c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y) := (inlEmb Wᵒᵈ W).trans f
    have hleft : Emb Wᵒᵈ (c ⊕ₗ W) := by
      refine emb_univ.trans (emb_left_of g fun v _ => ?_)
      have : g v < k0 := f.lt_iff_lt.2 (Lex.inl_lt_inr _ _)
      rw [← toLex_ofLex k0, hk] at this
      rcases hb : ofLex (g v) with l | r
      · exact ⟨l, rfl⟩
      · rw [← toLex_ofLex (g v), hb] at this
        exact absurd this Lex.not_inr_lt_inl
    rcases dual_split hT hleft with h | h
    · exact hc.2 h
    · exact not_emb_dual h
  · -- a final segment of the `θ`-copy lies in `θ* + y`
    let g : W ↪o (c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y) := (inrEmb Wᵒᵈ W).trans f
    have hright : Emb W (Wᵒᵈ ⊕ₗ y) := by
      refine (hT w0).trans (emb_right_of g fun v hv => ?_)
      have : k0 ≤ g v := f.monotone (Lex.inr_le_inr_iff.2 hv)
      rw [← toLex_ofLex k0, hk] at this
      rcases hb : ofLex (g v) with l | r
      · rw [← toLex_ofLex (g v), hb] at this
        exact absurd this Lex.not_inr_le_inl
      · exact ⟨r, rfl⟩
    rcases tail_split hT hright with h | h
    · exact not_emb_into_dual h
    · exact hy.1 h

/-- **25.29, minimality**: if `z` contains a copy of `c + θ` and a copy of `θ* + y` but no
copy of `θ* + θ`, then `c + θ + θ* + y ≤ z`. -/
theorem join_min [NoMaxOrder W] [Nonempty W] (hT : TailEmb W) {c y : Type u} [LinearOrder c]
    [LinearOrder y] {Z : Type v} [LinearOrder Z] (C : c ⊕ₗ W ↪o Z) (M : Wᵒᵈ ⊕ₗ y ↪o Z)
    (hno : ¬ Emb (Wᵒᵈ ⊕ₗ W) Z) : Emb ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y)) Z := by
  -- every point of the `θ`-copy lies below every point of the `θ*`-copy
  have key : ∀ (m : Wᵒᵈ) (k : W), C (toLex (inr k)) < M (toLex (inl m)) := by
    intro m k
    by_contra hn
    push Not at hn
    obtain ⟨k', hk'⟩ := exists_gt k
    obtain ⟨t⟩ := hT (OrderDual.ofDual m)
    obtain ⟨t'⟩ := hT k'
    refine hno ⟨OrderEmbedding.ofStrictMono (fun s => match ofLex s with
      | inl v => M (toLex (inl (OrderDual.toDual (t (OrderDual.ofDual v)).1)))
      | inr w => C (toLex (inr (t' w).1))) ?_⟩
    rintro (a | a) (b | b) hab
    · have hab' : a < b := Lex.inl_lt_inl_iff.1 hab
      refine M.lt_iff_lt.2 (Lex.inl_lt_inl_iff.2 ?_)
      exact OrderDual.toDual_lt_toDual.2
        (show ((t (OrderDual.ofDual b)) : W) < t (OrderDual.ofDual a) from t.lt_iff_lt.2 hab')
    · have h1 : M (toLex (inl (OrderDual.toDual (t (OrderDual.ofDual a)).1))) ≤
          M (toLex (inl m)) :=
        M.monotone (Lex.inl_le_inl_iff.2 (OrderDual.toDual_le_toDual.2 (t _).2))
      have h2 : C (toLex (inr k)) < C (toLex (inr (t' b).1)) :=
        C.lt_iff_lt.2 (Lex.inr_lt_inr_iff.2 (hk'.trans_le (t' b).2))
      exact (h1.trans hn).trans_lt h2
    · exact absurd hab Lex.not_inr_lt_inl
    · exact C.lt_iff_lt.2 (Lex.inr_lt_inr_iff.2 (t'.lt_iff_lt.2 (Lex.inr_lt_inr_iff.1 hab)))
  obtain ⟨w0⟩ := ‹Nonempty W›
  have hCM : ∀ a b, C a < M b := by
    intro a b
    -- reduce to points of the `θ`-part and of the `θ*`-part
    have hA : ∃ k, C a < C (toLex (inr k)) := by
      rcases ha : ofLex a with x | k
      · exact ⟨w0, C.lt_iff_lt.2 (by rw [← toLex_ofLex a, ha]; exact Lex.inl_lt_inr _ _)⟩
      · obtain ⟨k', hk'⟩ := exists_gt k
        exact ⟨k', C.lt_iff_lt.2 (by rw [← toLex_ofLex a, ha]; exact Lex.inr_lt_inr_iff.2 hk')⟩
    have hB : ∃ m, M (toLex (inl m)) ≤ M b := by
      rcases hb : ofLex b with m | yv
      · exact ⟨m, le_of_eq (by rw [← toLex_ofLex b, hb])⟩
      · exact ⟨OrderDual.toDual w0, M.monotone (by
          rw [← toLex_ofLex b, hb]; exact (Lex.inl_lt_inr _ _).le)⟩
    obtain ⟨k, hk⟩ := hA
    obtain ⟨m, hm⟩ := hB
    exact (hk.trans (key m k)).trans_le hm
  refine ⟨OrderEmbedding.ofStrictMono (fun s => match ofLex s with
    | inl a => C a
    | inr b => M b) ?_⟩
  rintro (a | a) (b | b) hab
  · exact C.lt_iff_lt.2 (Lex.inl_lt_inl_iff.1 hab)
  · exact hCM a b
  · exact absurd hab Lex.not_inr_lt_inl
  · exact M.lt_iff_lt.2 (Lex.inr_lt_inr_iff.1 hab)

/-- **Lemma 25.29 (generalized spacer join), combined.**  For `θ`-admissible `c, y`,
`c ⊞_θ y = (c + θ) + (θ* + y)` contains `c + θ` and `θ* + y`, omits `θ* + θ`, and embeds in
every order with these three properties. -/
theorem join_isLeast [WellFoundedLT W] [NoMaxOrder W] [Nonempty W] (hT : TailEmb W)
    {c y : Type u} [LinearOrder c] [LinearOrder y] (hc : Adm W c) (hy : Adm W y) :
    (Emb (c ⊕ₗ W) ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y)) ∧ Emb (Wᵒᵈ ⊕ₗ y) ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y)) ∧
      ¬ Emb (Wᵒᵈ ⊕ₗ W) ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y))) ∧
    ∀ (Z : Type u) [LinearOrder Z], Emb (c ⊕ₗ W) Z → Emb (Wᵒᵈ ⊕ₗ y) Z →
      ¬ Emb (Wᵒᵈ ⊕ₗ W) Z → Emb ((c ⊕ₗ W) ⊕ₗ (Wᵒᵈ ⊕ₗ y)) Z :=
  ⟨⟨emb_sum_left, emb_sum_right, join_mem hT hc hy⟩,
    fun _ _ ⟨C⟩ ⟨M⟩ hno => join_min hT C M hno⟩

end Join

/-! ## The transfer principle behind Corollary 25.30 (any poset) -/

section Transfer

variable {Q : Type*} [PartialOrder Q]

/-- **Transfer (25.30, order-theoretic core).**  If `m` is least in
`{z : a ≤ z ∧ b ≤ z ∧ ¬ s ≤ z}` and the automorphism `f` fixes `s`, then `f m` is least in
`{z : f a ≤ z ∧ f b ≤ z ∧ ¬ s ≤ z}`.  With `b = θ` (`f θ = θ`) and `s = θ + 1` this is
25.30(a) (for `a = x`, `m = x + θ`); with `a = c + θ`, `b = θ* + y`, `s = θ* + θ` it is
25.30(c). -/
theorem transfer_isLeast (f : Q ≃o Q) {a b s m : Q} (hs : f s = s)
    (hm : IsLeast {z | a ≤ z ∧ b ≤ z ∧ ¬ s ≤ z} m) :
    IsLeast {z | f a ≤ z ∧ f b ≤ z ∧ ¬ s ≤ z} (f m) := by
  obtain ⟨⟨h1, h2, h3⟩, hlow⟩ := hm
  refine ⟨⟨f.monotone h1, f.monotone h2, fun h => h3 ?_⟩, ?_⟩
  · rw [← hs] at h; exact f.le_iff_le.1 h
  · rintro z ⟨hz1, hz2, hz3⟩
    have : m ≤ f.symm z := by
      refine hlow ⟨?_, ?_, fun h => hz3 ?_⟩
      · rw [← f.le_iff_le, f.apply_symm_apply]; exact hz1
      · rw [← f.le_iff_le, f.apply_symm_apply]; exact hz2
      · have := f.monotone h; rwa [hs, f.apply_symm_apply] at this
    have := f.monotone this
    rwa [f.apply_symm_apply] at this

/-- Consequence: if both minima exist, `f` maps one to the other. -/
theorem transfer_eq (f : Q ≃o Q) {a b s m m' : Q} (hs : f s = s)
    (hm : IsLeast {z | a ≤ z ∧ b ≤ z ∧ ¬ s ≤ z} m)
    (hm' : IsLeast {z | f a ≤ z ∧ f b ≤ z ∧ ¬ s ≤ z} m') : f m = m' :=
  (transfer_isLeast f hs hm).unique hm'

end Transfer

end R19Cap
