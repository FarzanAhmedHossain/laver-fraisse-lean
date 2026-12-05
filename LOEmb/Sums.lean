import LOEmb.Basic

/-!
# ω-sums, R-sums, gluing, first block, and the T1 block criterion
-/

universe u v w

namespace LOEmb

open Sum OrderDual

/-! ## Helpers for `Σₗ` -/

section SigmaHelpers

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]

/-- Extract the component of an element of `Σₗ i, A i` lying in a known block. -/
def sget (l : I) (x : Σₗ i, A i) (h : (ofLex x).1 = l) : A l := h ▸ (ofLex x).2

theorem sget_lt {l : I} {x y : Σₗ i, A i} (hx : (ofLex x).1 = l) (hy : (ofLex y).1 = l)
    (hxy : x < y) : sget l x hx < sget l y hy := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  change j = l at hx
  change k = l at hy
  subst hx; subst hy
  rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem sigma_fst_le_of_lt {x y : Σₗ i, A i} (h : x < y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h.le
  · exact le_rfl

theorem sigma_lt_of_fst_lt {x y : Σₗ i, A i} (h : (ofLex x).1 < (ofLex y).1) : x < y := by
  rcases x with ⟨j, a⟩
  rcases y with ⟨k, b⟩
  exact Sigma.Lex.left _ _ h

theorem sigma_fst_le_of_le {x y : Σₗ i, A i} (h : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases h.lt_or_eq with h | rfl
  · exact sigma_fst_le_of_lt h
  · exact le_rfl

end SigmaHelpers

/-- A subtype embedding: restricting the codomain of an order embedding. -/
def embCod {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (f : α ↪o β) (S : Set β)
    (h : ∀ a, f a ∈ S) : α ↪o S :=
  OrderEmbedding.ofStrictMono (fun a => ⟨f a, h a⟩) fun _ _ hab => f.strictMono hab

/-! ## R-sums -/

/-- The regularity condition for an ω-sum: each `A n` embeds into `A m` for infinitely many `m`. -/
def RReg (A : ℕ → Type u) [∀ n, LinearOrder (A n)] : Prop :=
  ∀ n N, ∃ m, N ≤ m ∧ Emb (A n) (A m)

section RSum

variable {A : ℕ → Type u} [∀ n, LinearOrder (A n)]

/-- (B) An R-sum embeds into every nonempty final segment of itself. -/
theorem RReg.rightIndec (hA : RReg A) : RightIndec (Σₗ n, A n) := by
  intro S hS ⟨x0, hx0⟩
  set n := (ofLex x0).1
  choose m hm hemb using hA
  -- indices j 0 < j 1 < ... all > n with A k ≤ A (j k)
  let j : ℕ → ℕ := fun k => Nat.rec (m 0 (n + 1)) (fun k jk => m (k + 1) (jk + 1)) k
  have hj0 : j 0 = m 0 (n + 1) := rfl
  have hjs : ∀ k, j (k + 1) = m (k + 1) (j k + 1) := fun k => rfl
  have hjmono : StrictMono j := strictMono_nat_of_lt_succ fun k => by
    rw [hjs]; exact Nat.lt_of_succ_le (hm _ _)
  have hjn : ∀ k, n < j k := by
    intro k
    calc n < n + 1 := Nat.lt_succ_self n
      _ ≤ j 0 := hm _ _
      _ ≤ j k := hjmono.monotone (Nat.zero_le k)
  have hk : ∀ k, Emb (A k) (A (j k)) := by
    intro k; cases k with
    | zero => exact hemb _ _
    | succ k => rw [hjs]; exact hemb _ _
  let F := sigmaLexMapEmb (OrderEmbedding.ofStrictMono j hjmono) fun k => (hk k).some
  refine ⟨embCod F S fun a => hS ?_ hx0⟩
  apply le_of_lt
  apply sigma_lt_of_fst_lt
  exact hjn _

theorem RReg.indec (hA : RReg A) : Indec (Σₗ n, A n) := hA.rightIndec.indec

/-- An R-sum has no maximum. -/
theorem RReg.exists_gt (hA : RReg A) (w : Σₗ n, A n) : ∃ w', w < w' := by
  obtain ⟨m, hm, ⟨g⟩⟩ := hA (ofLex w).1 ((ofLex w).1 + 1)
  refine ⟨toLex ⟨m, g (ofLex w).2⟩, sigma_lt_of_fst_lt ?_⟩
  exact Nat.lt_of_succ_le hm

end RSum

/-! ## Gluing -/

section Glue

variable {W : Type v} [LinearOrder W] {Z : ℕ → Type w} [∀ n, LinearOrder (Z n)]

/-- (G), general form: if `W` is right-indecomposable without maximum and every `Z n + 1`
embeds into `W`, then `Σ Z n` embeds into `W`. -/
theorem glue_of_rightIndec (hR : RightIndec W) (hmax : ∀ w : W, ∃ w', w < w')
    (hZ : ∀ n, Emb (Z n ⊕ₗ Pt) W) : Emb (Σₗ n, Z n) W := by
  obtain ⟨f0⟩ := hZ 0
  let w0 : W := f0 (toLex (inr ()))
  have he : ∀ n (w : W), Emb (Z n ⊕ₗ Pt) (Set.Ioi w) := fun n w =>
    (hZ n).trans (hR _ (IsUpperSet.Ioi w) (hmax w))
  let e := fun n w => (he n w).some
  let p : ℕ → W := fun k => Nat.rec w0 (fun k pk => ((e k pk) (toLex (inr ()))).1) k
  have hps : ∀ k, p (k + 1) = ((e k (p k)) (toLex (inr ()))).1 := fun k => rfl
  let g : ∀ k, Z k → W := fun k z => ((e k (p k)) (toLex (inl z))).1
  have hg1 : ∀ k z, p k < g k z := fun k z => ((e k (p k)) (toLex (inl z))).2
  have hg2 : ∀ k z, g k z < p (k + 1) := fun k z => by
    rw [hps]
    exact (e k (p k)).strictMono (Lex.inl_lt_inr _ _)
  have hpmono : StrictMono p := strictMono_nat_of_lt_succ fun k => by
    rw [hps]; exact ((e k (p k)) (toLex (inr ()))).2
  refine Emb.ofStrictMono (fun x => g (ofLex x).1 (ofLex x).2) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · calc g i a < p (i + 1) := hg2 i a
      _ ≤ p i' := hpmono.monotone (Nat.succ_le_of_lt h)
      _ < g i' a' := hg1 i' a'
  · exact (e _ _).strictMono (Lex.inl_strictMono h)

/-- (G) Gluing into an R-sum. -/
theorem RReg.glue {A : ℕ → Type u} [∀ n, LinearOrder (A n)] (hA : RReg A)
    (hZ : ∀ n, Emb (Z n ⊕ₗ Pt) (Σₗ n, A n)) : Emb (Σₗ n, Z n) (Σₗ n, A n) :=
  glue_of_rightIndec hA.rightIndec hA.exists_gt hZ

end Glue

/-! ## (C) First block -/

/-- (C) A nonempty left-indecomposable order embedded in a well-ordered sum embeds into the
first block it meets. -/
theorem LeftIndec.emb_block_of_wellFoundedLT {L : Type u} [LinearOrder L] [Nonempty L]
    (hL : LeftIndec L) {I : Type v} [LinearOrder I] [WellFoundedLT I] {C : I → Type w}
    [∀ i, LinearOrder (C i)] (h : Emb L (Σₗ i, C i)) : ∃ i, Emb L (C i) := by
  obtain ⟨f⟩ := h
  let T : Set I := {i | ∃ l, (ofLex (f l)).1 = i}
  have hT : T.Nonempty := ⟨_, Classical.arbitrary L, rfl⟩
  let i0 := (wellFounded_lt (α := I)).min T hT
  have hi0 : i0 ∈ T := (wellFounded_lt (α := I)).min_mem T hT
  have hmin : ∀ l, i0 ≤ (ofLex (f l)).1 := fun l =>
    not_lt.1 ((wellFounded_lt (α := I)).not_lt_min T (x := (ofLex (f l)).1) ⟨l, rfl⟩)
  let S : Set L := {l | (ofLex (f l)).1 = i0}
  have hS : IsLowerSet S := by
    intro a b hba ha
    exact le_antisymm (ha ▸ sigma_fst_le_of_le (f.monotone hba)) (hmin b)
  obtain ⟨l0, hl0⟩ := hi0
  obtain ⟨g⟩ := hL S hS ⟨l0, hl0⟩
  refine ⟨i0, (Emb.of g).trans ?_⟩
  exact Emb.ofStrictMono (fun l => sget i0 (f l.1) l.2) fun a b hab =>
    sget_lt _ _ (f.strictMono hab)

/-- (C) for ω-sums. -/
theorem LeftIndec.emb_block_nat {L : Type u} [LinearOrder L] [Nonempty L]
    (hL : LeftIndec L) {C : ℕ → Type w} [∀ i, LinearOrder (C i)] (h : Emb L (Σₗ i, C i)) :
    ∃ i, Emb L (C i) := hL.emb_block_of_wellFoundedLT h

/-! ## Strong indecomposability over finite sums -/

/-- Splitting an order along a lower set. -/
theorem emb_split {β : Type u} [LinearOrder β] (S : Set β) (hS : IsLowerSet S) :
    Emb β ((S : Type u) ⊕ₗ ((Sᶜ : Set β) : Type u)) := by
  classical
  refine Emb.ofStrictMono (fun b => if h : b ∈ S then toLex (inl ⟨b, h⟩) else toLex (inr ⟨b, h⟩))
    ?_
  intro b b' hbb'
  by_cases h : b ∈ S <;> by_cases h' : b' ∈ S
  · simp only [h, h', dite_true]; exact Lex.inl_strictMono hbb'
  · simp only [h, h', dite_true, dite_false]; exact Lex.inl_lt_inr _ _
  · exact absurd (hS hbb'.le h') h
  · simp only [h, h', dite_false]; exact Lex.inr_strictMono hbb'

/-- (SI) for finitely many fibres: if an indecomposable nonempty `α` embeds into `β` and
`π : β → I` is monotone with `I` finite, then `α` embeds into a single fibre of `π`. -/
theorem Indec.exists_fiber {α : Type} [LinearOrder α] [Nonempty α] (hα : Indec α)
    {I : Type u} [LinearOrder I] [Finite I] {β : Type} [LinearOrder β] (h : Emb α β)
    (π : β → I) (hπ : Monotone π) : ∃ i, Emb α {b // π b = i} := by
  classical
  have := Fintype.ofFinite I
  suffices H : ∀ s : Finset I, ∀ (β : Type) [LinearOrder β], Emb α β → ∀ π : β → I,
      Monotone π → (∀ b, π b ∈ s) → ∃ i, Emb α {b // π b = i} from
    H Finset.univ β h π hπ fun _ => Finset.mem_univ _
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro β _ h π _ hs
    obtain ⟨b⟩ := h.nonempty
    exact absurd (hs b) (Finset.notMem_empty _)
  | insert a s hlt ih =>
    intro β _ h π hπ hs
    let S : Set β := {b | π b < a}
    have hS : IsLowerSet S := fun b b' hle hb => lt_of_le_of_lt (hπ hle) hb
    rcases hα _ _ (h.trans (emb_split S hS)) with h1 | h2
    · obtain ⟨i, ⟨g⟩⟩ := ih S h1 (fun b => π b.1) (fun b b' hle => hπ hle) fun b => by
        rcases Finset.mem_insert.1 (hs b.1) with h' | h'
        · exact absurd (show π b.1 < a from b.2) (by rw [h']; exact lt_irrefl a)
        · exact h'
      refine ⟨i, (Emb.of g).trans ?_⟩
      exact Emb.ofStrictMono (fun x => ⟨x.1.1, x.2⟩) fun x y hxy => hxy
    · refine ⟨a, h2.trans ?_⟩
      refine Emb.ofStrictMono (fun x => ⟨x.1, ?_⟩) fun x y hxy => hxy
      rcases Finset.mem_insert.1 (hs x.1) with h' | h'
      · exact h'
      · exact absurd (hlt _ h') x.2

/-- (SI) for finite indexed sums. -/
theorem Indec.exists_block {α : Type} [LinearOrder α] [Nonempty α] (hα : Indec α)
    {I : Type} [LinearOrder I] [Finite I] {Y : I → Type} [∀ i, LinearOrder (Y i)]
    (h : Emb α (Σₗ i, Y i)) : ∃ i, Emb α (Y i) := by
  obtain ⟨i, hi⟩ := hα.exists_fiber h (fun x => (ofLex x).1) fun _ _ => sigma_fst_le_of_le
  exact ⟨i, hi.trans (Emb.ofStrictMono (fun x => sget i x.1 x.2) fun x y hxy => sget_lt _ _ hxy)⟩

/-! ## T1: the block criterion -/

section T1

variable {I J : Type} [LinearOrder I] [LinearOrder J] {Z : I → Type} {Y : J → Type}
  [∀ i, LinearOrder (Z i)] [∀ j, LinearOrder (Y j)]

/-- The easy direction of T1 (no hypotheses on the summands). -/
theorem emb_of_blocks (φ : I → J) (hφ : Monotone φ)
    (he : ∀ l, Emb (Σₗ i : {i // φ i = l}, Z i.1) (Y l)) : Emb (Σₗ i, Z i) (Σₗ j, Y j) := by
  let e := fun l => (he l).some
  let F : ∀ (l : J) (i : I), φ i = l → Z i → Σₗ j, Y j := fun l i h z =>
    toLex ⟨l, e l (toLex ⟨⟨i, h⟩, z⟩)⟩
  have hF : ∀ l l' i (h : φ i = l) (h' : φ i = l') z, F l i h z = F l' i h' z := by
    intro l l' i h h' z; subst h; subst h'; rfl
  refine Emb.ofStrictMono (fun x => F (φ (ofLex x).1) (ofLex x).1 rfl (ofLex x).2) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · rcases (hφ h.le).lt_or_eq with hlt | heq
    · exact Sigma.Lex.left _ _ hlt
    · show F (φ i) i rfl a < F (φ i') i' rfl a'
      rw [hF (φ i) (φ i') i rfl heq a]
      exact Sigma.Lex.right _ _ ((e _).strictMono (Sigma.Lex.left _ _ h))
  · exact Sigma.Lex.right _ _ ((e _).strictMono (Sigma.Lex.right _ _ h))

/-- The hard direction of T1: requires the left summands to be (strongly) indecomposable
and nonempty, and the right index set to be finite. -/
theorem blocks_of_emb [Finite J] (hZ : ∀ i, Indec (Z i)) [∀ i, Nonempty (Z i)]
    (h : Emb (Σₗ i, Z i) (Σₗ j, Y j)) :
    ∃ φ : I → J, Monotone φ ∧ ∀ l, Emb (Σₗ i : {i // φ i = l}, Z i.1) (Y l) := by
  obtain ⟨f⟩ := h
  have hfib : ∀ i, ∃ l, Emb (Z i) {z : Z i // (ofLex (f (toLex ⟨i, z⟩))).1 = l} := fun i =>
    (hZ i).exists_fiber (Emb.refl _) _ fun z z' hzz' =>
      sigma_fst_le_of_le (f.monotone (by
        rcases hzz'.lt_or_eq with hlt | rfl
        · exact le_of_lt (show (toLex ⟨i, z⟩ : Σₗ i, Z i) < toLex ⟨i, z'⟩ from
            Sigma.Lex.right _ _ hlt)
        · exact le_rfl))
  choose φ hφ using hfib
  let g := fun i => (hφ i).some
  let H : ∀ i, Z i → Σₗ j, Y j := fun i z => f (toLex ⟨i, (g i z).1⟩)
  have hH : ∀ i z, (ofLex (H i z)).1 = φ i := fun i z => (g i z).2
  have hHlt : ∀ i i' z z', i < i' → H i z < H i' z' := fun i i' z z' hii' =>
    f.strictMono (Sigma.Lex.left _ _ hii')
  refine ⟨φ, ?_, ?_⟩
  · intro i i' hii'
    rcases hii'.lt_or_eq with hlt | rfl
    · have := sigma_fst_le_of_lt
        (hHlt i i' (Classical.arbitrary _) (Classical.arbitrary _) hlt)
      rwa [hH, hH] at this
    · exact le_rfl
  · intro l
    refine Emb.ofStrictMono (fun x => sget l (H (ofLex x).1.1 (ofLex x).2)
      ((hH _ _).trans (ofLex x).1.2)) ?_
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨i', hi'⟩, a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact sget_lt _ _ (hHlt _ _ _ _ h)
    · exact sget_lt _ _ (f.strictMono (Sigma.Lex.right _ _ ((g _).strictMono h)))

/-- **T1 (block criterion).** For nonempty strongly indecomposable `Z i` (any linear index
`I`) and a finite linearly ordered index `J`, `Σ Z ≤ Σ Y` iff there is a monotone
`φ : I → J` such that for each `l` the sum of the `Z i` with `φ i = l` embeds into `Y l`. -/
theorem T1 [Finite J] (hZ : ∀ i, Indec (Z i)) [∀ i, Nonempty (Z i)] :
    Emb (Σₗ i, Z i) (Σₗ j, Y j) ↔
      ∃ φ : I → J, Monotone φ ∧ ∀ l, Emb (Σₗ i : {i // φ i = l}, Z i.1) (Y l) :=
  ⟨blocks_of_emb hZ, fun ⟨φ, hφ, he⟩ => emb_of_blocks φ hφ he⟩

/-- T1 in the `Fin r`, `Fin m` form of the report. -/
theorem T1_fin {r m : ℕ} {Z : Fin r → Type} {Y : Fin m → Type} [∀ i, LinearOrder (Z i)]
    [∀ j, LinearOrder (Y j)] (hZ : ∀ i, Indec (Z i)) [∀ i, Nonempty (Z i)] :
    Emb (Σₗ i, Z i) (Σₗ j, Y j) ↔
      ∃ φ : Fin r → Fin m, Monotone φ ∧ ∀ l, Emb (Σₗ i : {i // φ i = l}, Z i.1) (Y l) :=
  T1 hZ

end T1

/-! ## L-sums (mirror of (B)) -/

section LSum

variable {A : ℕᵒᵈ → Type u} [∀ n, LinearOrder (A n)]

/-- Regularity for an ω*-sum `… + A 2 + A 1 + A 0` (indexed by `ℕᵒᵈ`). -/
def LReg (A : ℕᵒᵈ → Type u) [∀ n, LinearOrder (A n)] : Prop :=
  ∀ n N : ℕ, ∃ m : ℕ, N ≤ m ∧ Emb (A (toDual n)) (A (toDual m))

/-- Mirror (B): an L-sum embeds into every nonempty initial segment of itself. -/
theorem LReg.leftIndec (hA : LReg A) : LeftIndec (Σₗ n, A n) := by
  intro S hS ⟨x0, hx0⟩
  set n : ℕ := ofDual (ofLex x0).1
  choose m hm hemb using hA
  let j : ℕ → ℕ := fun k => Nat.rec (m 0 (n + 1)) (fun k jk => m (k + 1) (jk + 1)) k
  have hjs : ∀ k, j (k + 1) = m (k + 1) (j k + 1) := fun k => rfl
  have hjmono : StrictMono j := strictMono_nat_of_lt_succ fun k => by
    rw [hjs]; exact Nat.lt_of_succ_le (hm _ _)
  have hjn : ∀ k, n < j k := by
    intro k
    calc n < n + 1 := Nat.lt_succ_self n
      _ ≤ j 0 := hm _ _
      _ ≤ j k := hjmono.monotone (Nat.zero_le k)
  have hk : ∀ k, Emb (A (toDual k)) (A (toDual (j k))) := by
    intro k; cases k with
    | zero => exact hemb _ _
    | succ k => rw [hjs]; exact hemb _ _
  let F := sigmaLexMapEmb (A := A) (B := A) (OrderEmbedding.ofStrictMono j hjmono).dual
    fun k => (hk (ofDual k)).some
  refine ⟨embCod F S fun a => hS ?_ hx0⟩
  apply le_of_lt
  apply sigma_lt_of_fst_lt
  exact hjn _

theorem LReg.indec (hA : LReg A) : Indec (Σₗ n, A n) := hA.leftIndec.indec

/-- (C) specialised to L-sums. -/
theorem LReg.emb_block_of_wellFoundedLT (hA : LReg A) [Nonempty (Σₗ n, A n)] {I : Type v}
    [LinearOrder I] [WellFoundedLT I] {C : I → Type w} [∀ i, LinearOrder (C i)]
    (h : Emb (Σₗ n, A n) (Σₗ i, C i)) : ∃ i, Emb (Σₗ n, A n) (C i) :=
  hA.leftIndec.emb_block_of_wellFoundedLT h

end LSum

end LOEmb
