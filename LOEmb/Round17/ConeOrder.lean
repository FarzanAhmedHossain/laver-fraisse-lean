import LOEmb.Round15.Normalization

/-!
# Round 17: ZFC order lemmas for the cone section (report 23.26, 23.27)

* `trace e`: for an embedding `e : Z ↪o W ⊕ₗ U`, the set of points sent into `U`;
  it is an upper set (`isUpperSet_trace`) and embeds in `U` (`emb_trace`).
* `emb_sum_upper`: if `F ⊇ trace e` is an upper set then `Z ≤ W + F`.
* `removal` (Lemma 23.26).
* `shift` (Lemma 23.27) and its mirror `shift_mirror`.
-/

universe u v w

namespace LOEmb.Round17

open LOEmb Sum

section Trace

variable {Z : Type u} {W : Type v} {U : Type w} [LinearOrder Z] [LinearOrder W] [LinearOrder U]

/-- The trace of `Z` in the right summand `U`. -/
def trace (e : Z ↪o W ⊕ₗ U) : Set Z := {z | ∃ x : U, e z = toLex (inr x)}

omit [LinearOrder W] [LinearOrder U] in
theorem inl_or_inr (s : W ⊕ₗ U) : (∃ a, s = toLex (inl a)) ∨ ∃ b, s = toLex (inr b) := by
  rcases h : ofLex s with a | b
  · exact Or.inl ⟨a, by rw [← h]; rfl⟩
  · exact Or.inr ⟨b, by rw [← h]; rfl⟩

theorem not_mem_trace (e : Z ↪o W ⊕ₗ U) {z : Z} (hz : z ∉ trace e) :
    ∃ a, e z = toLex (inl a) := by
  rcases inl_or_inr (e z) with h | h
  · exact h
  · exact absurd h hz

theorem isUpperSet_trace (e : Z ↪o W ⊕ₗ U) : IsUpperSet (trace e) := by
  rintro z z' hzz' ⟨x, hx⟩
  rcases inl_or_inr (e z') with ⟨a, ha⟩ | h
  · have : e z ≤ e z' := e.monotone hzz'
    rw [hx, ha] at this
    exact absurd this (by simp)
  · exact h

/-- The trace embeds in `U`. -/
theorem emb_trace (e : Z ↪o W ⊕ₗ U) : Emb (trace e) U := by
  refine Emb.ofStrictMono (fun z => Classical.choose z.2) ?_
  intro z z' h
  have h1 := Classical.choose_spec z.2
  have h2 := Classical.choose_spec z'.2
  have : e z < e z' := e.strictMono h
  rw [h1, h2] at this
  exact Lex.inr_lt_inr_iff.1 this

/-- Main tool: if `F` is an upper set containing the trace then `Z ≤ W + F`. -/
theorem emb_sum_upper (e : Z ↪o W ⊕ₗ U) (F : Set Z) (hF : IsUpperSet F)
    (hsub : trace e ⊆ F) : Emb Z (W ⊕ₗ F) := by
  classical
  have hl : ∀ z, z ∉ F → ∃ a, e z = toLex (inl a) := fun z hz =>
    not_mem_trace e (fun h => hz (hsub h))
  refine Emb.ofStrictMono (fun z => if h : z ∈ F then toLex (inr ⟨z, h⟩)
    else toLex (inl (Classical.choose (hl z h)))) ?_
  intro z z' hzz'
  by_cases h' : z' ∈ F
  · by_cases h : z ∈ F
    · simp only [h, h', dite_true]
      exact Lex.inr_lt_inr_iff.2 hzz'
    · simp only [h, h', dite_true, dite_false]
      exact Lex.inl_lt_inr _ _
  · have h : z ∉ F := fun h => h' (hF hzz'.le h)
    simp only [h, h', dite_false]
    have := e.strictMono hzz'
    rw [Classical.choose_spec (hl z h), Classical.choose_spec (hl z' h')] at this
    exact Lex.inl_lt_inl_iff.2 (Lex.inl_lt_inl_iff.1 this)

/-- If the trace is empty then `Z ≤ W`. -/
theorem emb_left_of_trace_empty (e : Z ↪o W ⊕ₗ U) (h : trace e = ∅) : Emb Z W := by
  have hl : ∀ z, ∃ a, e z = toLex (inl a) := fun z =>
    not_mem_trace e (by rw [h]; exact Set.notMem_empty z)
  refine Emb.ofStrictMono (fun z => Classical.choose (hl z)) ?_
  intro z z' hzz'
  have := e.strictMono hzz'
  rw [Classical.choose_spec (hl z), Classical.choose_spec (hl z')] at this
  exact Lex.inl_lt_inl_iff.1 this

end Trace

/-- Upper sets of a linear order are comparable. -/
theorem upperSet_total {Z : Type u} [LinearOrder Z] {F G : Set Z} (hF : IsUpperSet F)
    (hG : IsUpperSet G) : F ⊆ G ∨ G ⊆ F := by
  by_contra hc
  rw [not_or, Set.not_subset, Set.not_subset] at hc
  obtain ⟨⟨a, haF, haG⟩, ⟨b, hbG, hbF⟩⟩ := hc
  rcases le_total a b with hab | hab
  · exact hbF (hF hab haF)
  · exact haG (hG hab hbG)

/-- **Lemma 23.26 (removal; ZFC).** -/
theorem removal {Z : Type u} {W : Type v} {U₁ U₂ : Type w} [LinearOrder Z] [LinearOrder W]
    [LinearOrder U₁] [LinearOrder U₂] (h₁ : Emb Z (W ⊕ₗ U₁)) (h₂ : Emb Z (W ⊕ₗ U₂)) :
    ∃ F : Set Z, IsUpperSet F ∧ Emb Z (W ⊕ₗ F) ∧ Emb F U₁ ∧ Emb F U₂ := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  rcases upperSet_total (isUpperSet_trace e₁) (isUpperSet_trace e₂) with h | h
  · refine ⟨trace e₁, isUpperSet_trace e₁, emb_sum_upper e₁ _ (isUpperSet_trace e₁) le_rfl,
      emb_trace e₁, ?_⟩
    exact (Emb.ofStrictMono (Set.inclusion h) (fun _ _ hh => hh)).trans (emb_trace e₂)
  · refine ⟨trace e₂, isUpperSet_trace e₂, emb_sum_upper e₂ _ (isUpperSet_trace e₂) le_rfl,
      ?_, emb_trace e₂⟩
    exact (Emb.ofStrictMono (Set.inclusion h) (fun _ _ hh => hh)).trans (emb_trace e₁)


/-! ### The shift lemma 23.27 -/

section Shift

variable {X : Type u} {R : Type v} {G : Type w} [LinearOrder X] [LinearOrder R] [LinearOrder G]

/-- `s` lies in the left summand. -/
def IsL (s : X ⊕ₗ G) : Prop := ∃ x, s = toLex (inl x)

theorem isL_of_lt {s : X ⊕ₗ G} {b : X} (h : s < toLex (inl b)) : ∃ a, s = toLex (inl a) ∧ a < b := by
  rcases inl_or_inr s with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨a, rfl, Lex.inl_lt_inl_iff.1 h⟩
  · exact absurd h (by simp)

variable (e : R ⊕ₗ X ↪o X ⊕ₗ G)

/-- `E = e ↾ X`. -/
def shE (x : X) : X ⊕ₗ G := e (toLex (inr x))

/-- One step of the iteration (points that escaped into `G` stay put). -/
def shStep (s : X ⊕ₗ G) : X ⊕ₗ G := Sum.elim (shE e) (fun c => toLex (inr c)) (ofLex s)

/-- The iterates `E^k(p)`. -/
def shIt (k : ℕ) (p : X) : X ⊕ₗ G := (shStep e)^[k] (toLex (inl p))

theorem shIt_zero (p : X) : shIt e 0 p = toLex (inl p) := rfl

theorem shIt_succ (k : ℕ) (p : X) : shIt e (k + 1) p = shStep e (shIt e k p) :=
  Function.iterate_succ_apply' _ _ _

theorem shIt_succ' (k : ℕ) (p x : X) (h : shE e p = toLex (inl x)) :
    shIt e (k + 1) p = shIt e k x := by
  unfold shIt
  rw [Function.iterate_succ_apply]
  congr 1

theorem shStep_inl (a : X) : shStep e (toLex (inl a)) = shE e a := rfl

theorem shStep_inr (c : G) : shStep e (toLex (inr c)) = toLex (inr c) := rfl

theorem isL_of_succ {k : ℕ} {p : X} (h : IsL (shIt e (k + 1) p)) : IsL (shIt e k p) := by
  rw [shIt_succ] at h
  rcases inl_or_inr (shIt e k p) with h' | ⟨c, hc⟩
  · exact h'
  · rw [hc, shStep_inr] at h
    obtain ⟨x, hx⟩ := h
    exact absurd hx (by simp)

/-- Monotonicity of the iterates as long as the larger point stays in `X`. -/
theorem shIt_lt {p q : X} (hpq : p < q) : ∀ k, IsL (shIt e k q) → shIt e k p < shIt e k q
  | 0, _ => Lex.inl_lt_inl_iff.2 hpq
  | k + 1, h => by
    obtain ⟨b, hb⟩ := isL_of_succ e h
    have ih := shIt_lt hpq k ⟨b, hb⟩
    rw [hb] at ih
    obtain ⟨a, ha, hab⟩ := isL_of_lt ih
    rw [shIt_succ, shIt_succ, ha, hb, shStep_inl, shStep_inl]
    exact e.strictMono (Lex.inr_lt_inr_iff.2 hab)

theorem isL_of_lt' {p q : X} (hpq : p < q) {k : ℕ} (h : IsL (shIt e k q)) : IsL (shIt e k p) := by
  obtain ⟨b, hb⟩ := h
  have := shIt_lt e hpq k ⟨b, hb⟩
  rw [hb] at this
  obtain ⟨a, ha, -⟩ := isL_of_lt this
  exact ⟨a, ha⟩

/-- `D = {p : E^k(p) ∈ X for all k}`. -/
def shD : Set X := {p | ∀ k, IsL (shIt e k p)}

theorem shD_lower {p q : X} (hpq : p ≤ q) (hq : q ∈ shD e) : p ∈ shD e := by
  rcases hpq.lt_or_eq with h | rfl
  · exact fun k => isL_of_lt' e h (hq k)
  · exact hq

theorem mem_shD_iff (p : X) : p ∈ shD e ↔ ∃ y ∈ shD e, shE e p = toLex (inl y) := by
  constructor
  · intro hp
    obtain ⟨y, hy⟩ := hp 1
    have hy' : shE e p = toLex (inl y) := by rw [← hy, shIt_succ]; rfl
    refine ⟨y, fun k => ?_, hy'⟩
    rw [← shIt_succ' e k p y hy']
    exact hp (k + 1)
  · rintro ⟨y, hy, hpy⟩ k
    cases k with
    | zero => exact ⟨p, rfl⟩
    | succ k => rw [shIt_succ' e k p y hpy]; exact hy k

/-- `D` is nonempty when `X` is not scattered. -/
theorem shD_nonempty [WellFoundedLT G] (hX : ¬ Scattered X) : (shD e).Nonempty := by
  classical
  by_contra hD
  rw [Set.not_nonempty_iff_eq_empty] at hD
  have hex : ∀ p : X, ∃ k, ¬ IsL (shIt e k p) := by
    intro p
    have : p ∉ shD e := by rw [hD]; exact Set.notMem_empty p
    simpa [shD] using this
  let n : X → ℕ := fun p => Nat.find (hex p)
  have hn_spec : ∀ p, ¬ IsL (shIt e (n p) p) := fun p => Nat.find_spec (hex p)
  have hn_min : ∀ p j, j < n p → IsL (shIt e j p) := fun p j hj => by
    have := Nat.find_min (hex p) hj
    simpa using this
  have hanti : ∀ p q : X, p < q → n q ≤ n p := by
    intro p q hpq
    apply Nat.find_min'
    intro h
    exact hn_spec p (isL_of_lt' e hpq h)
  obtain ⟨g⟩ : Emb ℚ X := by unfold Scattered at hX; exact not_not.1 hX
  have hm : ∃ m, ∃ q : ℚ, n (g q) = m := ⟨_, 0, rfl⟩
  obtain ⟨m, ⟨q0, hq0⟩, hmin⟩ : ∃ m, (∃ q, n (g q) = m) ∧ ∀ q, m ≤ n (g q) :=
    ⟨Nat.find hm, Nat.find_spec hm, fun q => Nat.find_min' hm ⟨q, rfl⟩⟩
  have hlev : ∀ q, q0 ≤ q → n (g q) = m := by
    intro q hq
    apply le_antisymm
    · rcases hq.lt_or_eq with h | rfl
      · rw [← hq0]; exact hanti _ _ (g.strictMono h)
      · exact hq0.le
    · exact hmin q
  have hm0 : m ≠ 0 := by
    intro h0
    have := hn_spec (g q0)
    rw [hq0, h0] at this
    exact this ⟨g q0, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  let s : ℕ → ℚ := fun i => q0 + 1 / ((i : ℚ) + 1)
  have hs_ge : ∀ i, q0 ≤ s i := fun i => by
    simp only [s]; have : (0 : ℚ) < 1 / ((i : ℚ) + 1) := by positivity
    linarith
  have hs_anti : StrictAnti s := by
    intro i j hij
    simp only [s]
    have : (1 : ℚ) / ((j : ℚ) + 1) < 1 / ((i : ℚ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      exact_mod_cast Nat.add_lt_add_right hij 1
    linarith
  -- points of the level set: E^{m'} lands in X, E^{m} in G
  have hlevL : ∀ i, IsL (shIt e m' (g (s i))) := fun i =>
    hn_min _ _ (by rw [hlev _ (hs_ge i), hm']; exact Nat.lt_succ_self _)
  have hlevR : ∀ i, ∃ c : G, shIt e m (g (s i)) = toLex (inr c) := by
    intro i
    rcases inl_or_inr (shIt e m (g (s i))) with h | h
    · exact absurd (by rw [hlev _ (hs_ge i)]; exact h) (hn_spec (g (s i)))
    · exact h
  let c : ℕ → G := fun i => Classical.choose (hlevR i)
  have hc : StrictAnti c := by
    intro i j hij
    have hlt : g (s j) < g (s i) := g.strictMono (hs_anti hij)
    have h1 := shIt_lt e hlt m' (hlevL i)
    obtain ⟨b, hb⟩ := hlevL i
    rw [hb] at h1
    obtain ⟨a, ha, hab⟩ := isL_of_lt h1
    have h2 : shIt e m (g (s j)) < shIt e m (g (s i)) := by
      rw [hm', shIt_succ, shIt_succ, ha, hb, shStep_inl, shStep_inl]
      exact e.strictMono (Lex.inr_lt_inr_iff.2 hab)
    rw [Classical.choose_spec (hlevR i), Classical.choose_spec (hlevR j)] at h2
    exact Lex.inr_lt_inr_iff.1 h2
  exact not_strictAnti_of_wellFoundedLT c hc

end Shift

/-- **Lemma 23.27 (shift; ZFC).** If `X` is not scattered, `G` is well-ordered and
`R + X ≤ X + G`, then `R + X ≤ X`. -/
theorem shift {X : Type u} {R : Type v} {G : Type w} [LinearOrder X] [LinearOrder R]
    [LinearOrder G] [WellFoundedLT G] (hX : ¬ Scattered X) (h : Emb (R ⊕ₗ X) (X ⊕ₗ G)) :
    Emb (R ⊕ₗ X) X := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨p0, hp0⟩ := shD_nonempty e hX
  let D := shD e
  let good : R ⊕ₗ X → Prop := fun z => ∃ y ∈ D, e z = toLex (inl y)
  have good_inr : ∀ x, good (toLex (inr x)) ↔ x ∈ D := fun x => (mem_shD_iff e x).symm
  have good_inl : ∀ r, good (toLex (inl r)) := by
    intro r
    obtain ⟨y0, hy0, hy0'⟩ := (mem_shD_iff e p0).1 hp0
    have : e (toLex (inl r)) < e (toLex (inr p0)) := e.strictMono (Lex.inl_lt_inr _ _)
    change _ < shE e p0 at this
    rw [hy0'] at this
    obtain ⟨y, hy, hyy⟩ := isL_of_lt this
    exact ⟨y, shD_lower e hyy.le hy0, hy⟩
  let Φ : R ⊕ₗ X → X := fun z => if h : good z then Classical.choose h
    else Sum.elim (fun _ => p0) id (ofLex z)
  have hΦg : ∀ z (h : good z), Φ z ∈ D ∧ e z = toLex (inl (Φ z)) := by
    intro z h
    simp only [Φ, h, dite_true]
    exact Classical.choose_spec h
  have hΦb : ∀ x, ¬ good (toLex (inr x)) → Φ (toLex (inr x)) = x := by
    intro x h
    simp only [Φ, h, dite_false]
    rfl
  refine Emb.ofStrictMono Φ ?_
  intro z z' hzz'
  by_cases hz' : good z'
  · by_cases hz : good z
    · have := e.strictMono hzz'
      rw [(hΦg z hz).2, (hΦg z' hz').2] at this
      exact Lex.inl_lt_inl_iff.1 this
    · exfalso
      rcases inl_or_inr z with ⟨r, rfl⟩ | ⟨x, rfl⟩
      · exact hz (good_inl r)
      rcases inl_or_inr z' with ⟨r', rfl⟩ | ⟨x', rfl⟩
      · exact absurd hzz' (by simp)
      have hx' : x' ∈ D := (good_inr x').1 hz'
      exact hz ((good_inr x).2 (shD_lower e (Lex.inr_lt_inr_iff.1 hzz').le hx'))
  · rcases inl_or_inr z' with ⟨r', rfl⟩ | ⟨x', rfl⟩
    · exact absurd (good_inl r') hz'
    rw [hΦb x' hz']
    have hx' : x' ∉ D := fun h => hz' ((good_inr x').2 h)
    by_cases hz : good z
    · have hmem := (hΦg z hz).1
      by_contra hle
      exact hx' (shD_lower e (not_lt.1 hle) hmem)
    · rcases inl_or_inr z with ⟨r, rfl⟩ | ⟨x, rfl⟩
      · exact absurd (good_inl r) hz
      rw [hΦb x hz]
      exact Lex.inr_lt_inr_iff.1 hzz'

/-- **Lemma 23.27, mirror form.** If `X` is not scattered, `G` is well-ordered and
`X + R ≤ G* + X`, then `X + R ≤ X`. -/
theorem shift_mirror {X : Type u} {R : Type v} {G : Type w} [LinearOrder X] [LinearOrder R]
    [LinearOrder G] [WellFoundedLT G] (hX : ¬ Scattered X) (h : Emb (X ⊕ₗ R) (Gᵒᵈ ⊕ₗ X)) :
    Emb (X ⊕ₗ R) X := by
  have hX' : ¬ Scattered Xᵒᵈ := by rwa [scattered_dual_iff]
  have h' : Emb (Rᵒᵈ ⊕ₗ Xᵒᵈ) (Xᵒᵈ ⊕ₗ G) := by
    have h1 : Emb (X ⊕ₗ R)ᵒᵈ (Gᵒᵈ ⊕ₗ X)ᵒᵈ := h.dual
    have h2 : Emb (Gᵒᵈ ⊕ₗ X)ᵒᵈ (Xᵒᵈ ⊕ₗ G) :=
      Emb.ofIso ((OrderIso.sumLexDualAntidistrib _ _).trans
        (OrderIso.sumLexCongr (OrderIso.refl _) (OrderIso.dualDual G)))
    exact (Emb.ofIso (OrderIso.sumLexDualAntidistrib X R).symm).trans (h1.trans h2)
  have := shift hX' h'
  have h3 : Emb (X ⊕ₗ R)ᵒᵈ Xᵒᵈ :=
    (Emb.ofIso (OrderIso.sumLexDualAntidistrib X R)).trans this
  exact emb_dual_iff.1 h3


/-! ### R-open orders and auxiliary facts -/

/-- `L` is R-open: `T(L) = ∅`, i.e. no nonempty final segment of `L` is well-ordered. -/
def ROpen (L : Type u) [LinearOrder L] : Prop :=
  ∀ F : Set L, IsUpperSet F → F.Nonempty → ¬ WellFoundedLT F

/-- The complement of the trace embeds in the left summand. -/
theorem emb_compl_trace {Z : Type u} {W : Type v} {U : Type w} [LinearOrder Z] [LinearOrder W]
    [LinearOrder U] (e : Z ↪o W ⊕ₗ U) : Emb ((trace e)ᶜ : Set Z) W := by
  have hl : ∀ z : ((trace e)ᶜ : Set Z), ∃ a, e z = toLex (inl a) := fun z => not_mem_trace e z.2
  refine Emb.ofStrictMono (fun z => Classical.choose (hl z)) ?_
  intro z z' hzz'
  have := e.strictMono (show (z : Z) < z' from hzz')
  rw [Classical.choose_spec (hl z), Classical.choose_spec (hl z')] at this
  exact Lex.inl_lt_inl_iff.1 this

/-- An R-open order embedded in `A + G` with `G` well-ordered embeds in `A`. -/
theorem ROpen.emb_left {V : Type u} {A : Type v} {G : Type w} [LinearOrder V] [LinearOrder A]
    [LinearOrder G] [WellFoundedLT G] (hV : ROpen V) (h : Emb V (A ⊕ₗ G)) : Emb V A := by
  obtain ⟨e⟩ := h
  apply emb_left_of_trace_empty e
  by_contra hne
  have : WellFoundedLT (trace e) := Round15.wellFoundedLT_of_emb (emb_trace e)
  exact hV _ (isUpperSet_trace e) (Set.ne_empty_iff_nonempty.1 hne) this

/-- Splitting along an upper set: `Y ≡ Fᶜ + F`. -/
theorem equi_split_upper {Y : Type u} [LinearOrder Y] (F : Set Y) (hF : IsUpperSet F) :
    Equi Y ((Fᶜ : Set Y) ⊕ₗ F) := by
  classical
  constructor
  · refine Emb.ofStrictMono (fun y => if h : y ∈ F then toLex (inr ⟨y, h⟩)
      else toLex (inl ⟨y, h⟩)) ?_
    intro y y' hyy'
    by_cases h' : y' ∈ F
    · by_cases h : y ∈ F
      · simp only [h, h', dite_true]; exact Lex.inr_lt_inr_iff.2 hyy'
      · simp only [h, h', dite_true, dite_false]; exact Lex.inl_lt_inr _ _
    · have h : y ∉ F := fun h => h' (hF hyy'.le h)
      simp only [h, h', dite_false]; exact Lex.inl_lt_inl_iff.2 hyy'
  · refine Emb.ofStrictMono (fun z : (Fᶜ : Set Y) ⊕ₗ F =>
      Sum.elim (fun a : (Fᶜ : Set Y) => (a : Y)) (fun b : F => (b : Y)) (ofLex z)) ?_
    intro z z' hzz'
    rcases inl_or_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases inl_or_inr z' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact (Lex.inl_lt_inl_iff.1 hzz' : a < a')
    · show (a : Y) < b'
      by_contra hle
      exact a.2 (hF (not_lt.1 hle) b'.2)
    · exact absurd hzz' (by simp)
    · exact (Lex.inr_lt_inr_iff.1 hzz' : b < b')

/-- An order in which every element has finitely many predecessors embeds in `ℕ`. -/
theorem emb_nat_of_finite_Iio {L : Type u} [LinearOrder L] (h : ∀ x : L, (Set.Iio x).Finite) :
    Emb L ℕ := by
  refine Emb.ofStrictMono (fun x => (Set.Iio x).ncard) ?_
  intro x y hxy
  apply Set.ncard_lt_ncard _ (h y)
  refine ⟨fun z hz => lt_trans hz hxy, fun hsub => ?_⟩
  exact lt_irrefl x (hsub hxy)

/-- `ω*·ω`, realized as `ℕ ×ₗ ℕᵒᵈ` (blocks indexed by the first coordinate). -/
abbrev OSO : Type := Lex (ℕ × ℕᵒᵈ)

/-- A well-ordered subset of `ω*·ω` meets each block in a finite set. -/
theorem finite_block {F : Set OSO} [WellFoundedLT F] (i : ℕ) :
    {n : ℕ | toLex (i, OrderDual.toDual n) ∈ F}.Finite := by
  by_contra hinf
  set S := {n : ℕ | toLex (i, OrderDual.toDual n) ∈ F}
  have : Infinite S := Set.infinite_coe_iff.2 hinf
  let φ := Nat.Subtype.orderIsoOfNat S
  let c : ℕ → F := fun k => ⟨toLex (i, OrderDual.toDual (φ k : ℕ)), (φ k).2⟩
  apply not_strictAnti_of_wellFoundedLT c
  intro a b hab
  show toLex (i, OrderDual.toDual (φ b : ℕ)) < toLex (i, OrderDual.toDual (φ a : ℕ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, φ.strictMono hab⟩

/-- A well-ordered subset of `ω*·ω` has order type at most `ω`. -/
theorem emb_nat_of_wf_sub_oso (F : Set OSO) [WellFoundedLT F] : Emb F ℕ := by
  apply emb_nat_of_finite_Iio
  intro x
  obtain ⟨⟨a, b⟩, hx⟩ := x
  let T : Set OSO := ⋃ i ∈ Finset.range (a + 1),
    (fun n : ℕ => toLex (i, OrderDual.toDual n)) '' {n | toLex (i, OrderDual.toDual n) ∈ F}
  have hT : T.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => (finite_block i).image _
  refine (hT.preimage (Subtype.val_injective.injOn)).subset ?_
  intro y hy
  obtain ⟨⟨c, d⟩, hyF⟩ := y
  have hlt : toLex (c, d) < toLex (a, b) := hy
  have hca : c ≤ a := by
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    rcases hlt with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  show toLex (c, d) ∈ T
  exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_range.2 (Nat.lt_succ_of_le hca),
    OrderDual.ofDual d, hyF, rfl⟩

/-- `X + ω*·ω` (lifted to any universe) is R-open. -/
theorem ROpen.sum_oso (X : Type u) [LinearOrder X] : ROpen (X ⊕ₗ ULift.{v} OSO) := by
  intro F hF ⟨z, hz⟩ hwf
  let N : ℕ := match ofLex z with
    | inl _ => 0
    | inr o => (ofLex o.down).1 + 1
  let w : ℕ → X ⊕ₗ ULift.{v} OSO := fun k => toLex (inr (ULift.up (toLex (N, OrderDual.toDual k))))
  have hw : ∀ k, w k ∈ F := by
    intro k
    apply hF _ hz
    rcases inl_or_inr z with ⟨a, rfl⟩ | ⟨o, rfl⟩
    · exact (Lex.inl_lt_inr _ _).le
    · apply le_of_lt
      apply Lex.inr_lt_inr_iff.2
      show o.down < toLex (N, OrderDual.toDual k)
      obtain ⟨⟨a, b⟩⟩ := o
      show toLex (a, b) < toLex (N, OrderDual.toDual k)
      rw [Prod.Lex.toLex_lt_toLex]
      left
      show a < a + 1
      exact Nat.lt_succ_self a
  apply not_strictAnti_of_wellFoundedLT (fun k => (⟨w k, hw k⟩ : F))
  intro a b hab
  show w b < w a
  apply Lex.inr_lt_inr_iff.2
  show toLex (N, OrderDual.toDual b) < toLex (N, OrderDual.toDual a)
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, hab⟩

/-- `X + ℚ` (lifted to any universe) is R-open. -/
theorem ROpen.sum_rat (X : Type u) [LinearOrder X] : ROpen (X ⊕ₗ ULift.{v} ℚ) := by
  intro F hF ⟨z, hz⟩ hwf
  let q0 : ℚ := match ofLex z with
    | inl _ => 0
    | inr o => o.down
  let w : ℕ → X ⊕ₗ ULift.{v} ℚ := fun k => toLex (inr (ULift.up (q0 + 1 / ((k : ℚ) + 1))))
  have hw : ∀ k, w k ∈ F := by
    intro k
    apply hF _ hz
    rcases inl_or_inr z with ⟨a, rfl⟩ | ⟨o, rfl⟩
    · exact (Lex.inl_lt_inr _ _).le
    · apply Lex.inr_le_inr_iff.2
      show o.down ≤ o.down + 1 / ((k : ℚ) + 1)
      have : (0 : ℚ) < 1 / ((k : ℚ) + 1) := by positivity
      linarith
  apply not_strictAnti_of_wellFoundedLT (fun k => (⟨w k, hw k⟩ : F))
  intro a b hab
  show w b < w a
  apply Lex.inr_lt_inr_iff.2
  show q0 + 1 / ((b : ℚ) + 1) < q0 + 1 / ((a : ℚ) + 1)
  have : (1 : ℚ) / ((b : ℚ) + 1) < 1 / ((a : ℚ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.add_lt_add_right hab 1
  linarith

/-- A nonempty reverse-well-ordered `X` does not satisfy `X + X ≤ X`. -/
theorem not_emb_sum_self_of_wfGT {X : Type u} [LinearOrder X] [WellFoundedGT X] (a : X) :
    ¬ Emb (X ⊕ₗ X) X := by
  rintro ⟨e⟩
  let g : X → X := fun x => e (toLex (inl x))
  let h : Xᵒᵈ → Xᵒᵈ := fun x => OrderDual.toDual (e (toLex (inr (OrderDual.ofDual x))))
  have hh : StrictMono h := fun x y hxy =>
    e.strictMono (Lex.inr_lt_inr_iff.2 (show OrderDual.ofDual y < OrderDual.ofDual x from hxy))
  have h1 : OrderDual.toDual (g a) ≤ h (OrderDual.toDual (g a)) := hh.le_apply
  have h2 : g a < e (toLex (inr (g a))) := e.strictMono (Lex.inl_lt_inr _ _)
  exact absurd h1 (not_le.2 h2)

end LOEmb.Round17
