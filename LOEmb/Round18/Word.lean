import LOEmb.Round16.LavDec

/-!
# Round 18: the word embedding lemma (report §24.2, Lemma 24.10)

Words are represented as *partitioned orders*: a linear order `Y` together with a monotone
map `p : Y → I` into a finite linear order `I`; the pieces are the fibres `p ⁻¹' {i}`
(convex, listed in the order of `I`).  A *CI-word* is one whose pieces are all `CutIndec`.
A Σ-word `Σₗ i, Y i` is the partitioned order `(Σₗ i, Y i, fst)` (`sigmaWord_*`).

* `emb_of_fibres` (gluing): if `g : A → K`, `h : B → K` are monotone and every fibre of `g`
  embeds into the corresponding fibre of `h`, then `A ≤ B`.
* `Valid p s π` (valid map): `π : I → J` monotone and `p⁻¹(π⁻¹{j}) ≤ s⁻¹{j}` for all `j`.
* `word_emb` (**Lemma 24.10, ⇒**) and `word_emb_iff` (**Lemma 24.10**): for a CI-word
  `(Y, p)` and any partitioned order `(W, s)` with finite nonempty index set,
  `Y ≤ W ↔ ∃ π, Valid p s π`.
* `Valid.comp` (composition), `Valid.id`, `Valid.sum` (slot-wise sums).
* `scattered_of_partition`, `sigmaScattered_sum`: closure facts used later.
-/

set_option linter.style.numericProjections false

universe u v w x

namespace LOEmb.Round18

open LOEmb LOEmb.Round16 Sum

/-! ## Two generic embedding constructions -/

/-- Lifting a strictly monotone map along a strictly monotone map. -/
theorem emb_of_lift {A : Type u} {B : Type v} {M : Type w} [LinearOrder A] [LinearOrder B]
    [LinearOrder M] (f : A → M) (hf : StrictMono f) (c : B → M) (hc : StrictMono c)
    (h : ∀ a, ∃ b, c b = f a) : Emb A B := by
  choose g hg using h
  refine Emb.ofStrictMono g fun a a' haa' => ?_
  have : c (g a) < c (g a') := by rw [hg, hg]; exact hf haa'
  exact hc.lt_iff_lt.1 this

/-- **Gluing.** If `g : A → K` and `h : B → K` are monotone and each fibre of `g` embeds into
the corresponding fibre of `h`, then `A` embeds into `B`. -/
theorem emb_of_fibres {A : Type u} {B : Type v} {K : Type w} [LinearOrder A] [LinearOrder B]
    [LinearOrder K] (g : A → K) (h : B → K) (hh : Monotone h) (hg : Monotone g)
    (hf : ∀ k, Emb (g ⁻¹' {k}) (h ⁻¹' {k})) : Emb A B := by
  let f : ∀ k, (g ⁻¹' {k}) ↪o (h ⁻¹' {k}) := fun k => (hf k).some
  let F : A → B := fun a => (f (g a) ⟨a, rfl⟩).1
  have hF : ∀ a, h (F a) = g a := fun a => (f (g a) ⟨a, rfl⟩).2
  have key : ∀ k k' (e : k = k') (x : A) (hx : g x = k) (hx' : g x = k'),
      ((f k ⟨x, hx⟩ : h ⁻¹' {k}) : B) = (f k' ⟨x, hx'⟩ : h ⁻¹' {k'}) := by
    rintro k _ rfl x hx hx'; rfl
  refine Emb.ofStrictMono F fun a a' haa' => ?_
  rcases (hg haa'.le).lt_or_eq with hlt | heq
  · by_contra hc
    have := hh (not_lt.1 hc)
    rw [hF, hF] at this
    exact absurd hlt (not_lt.2 this)
  · have e1 : F a' = (f (g a) ⟨a', heq.symm⟩ : B) := key _ _ heq.symm a' rfl heq.symm
    have e2 : F a = (f (g a) ⟨a, rfl⟩ : B) := rfl
    rw [e1, e2]
    exact (f (g a)).strictMono (show (⟨a, rfl⟩ : g ⁻¹' {g a}) < ⟨a', heq.symm⟩ from haa')

theorem emb_of_subset {Y : Type u} [LinearOrder Y] {S T : Set Y} (h : S ⊆ T) : Emb S T :=
  Emb.ofStrictMono (Set.inclusion h) fun _ _ hab => hab

/-! ## Valid maps -/

section Valid

variable {Y : Type u} {W : Type v} {V : Type w} [LinearOrder Y] [LinearOrder W] [LinearOrder V]
  {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]

/-- `π : I → J` is valid from the partitioned order `(Y, p)` into `(W, s)`. -/
def Valid (p : Y → I) (s : W → J) (π : I → J) : Prop :=
  Monotone π ∧ ∀ j, Emb (p ⁻¹' (π ⁻¹' {j})) (s ⁻¹' {j})

/-- **Lemma 24.10 (⇐).** -/
theorem Valid.emb {p : Y → I} {s : W → J} {π : I → J} (hp : Monotone p) (hs : Monotone s)
    (h : Valid p s π) : Emb Y W :=
  emb_of_fibres (π ∘ p) s hs (h.1.comp hp) h.2

theorem Valid.id (s : W → J) : Valid s s id :=
  ⟨monotone_id, fun _ => Emb.refl _⟩

/-- **Composition** of valid maps. -/
theorem Valid.comp {p : Y → I} {s : W → J} {r : V → L} {π : I → J} {δ : J → L}
    (hp : Monotone p) (hs : Monotone s) (hπ : Valid p s π) (hδ : Valid s r δ) :
    Valid p r (δ ∘ π) := by
  refine ⟨hδ.1.comp hπ.1, fun l => ?_⟩
  refine Emb.trans ?_ (hδ.2 l)
  refine emb_of_fibres (fun a : (p ⁻¹' ((δ ∘ π) ⁻¹' {l})) => π (p a))
    (fun b : (s ⁻¹' (δ ⁻¹' {l})) => s b) (fun _ _ h => hs h) (fun _ _ h => hπ.1 (hp h))
    (fun k => ?_)
  obtain ⟨f⟩ := hπ.2 k
  have mem : ∀ a : ((fun a : (p ⁻¹' ((δ ∘ π) ⁻¹' {l})) => π (p a)) ⁻¹' {k}),
      s (f ⟨a.1.1, a.2⟩ : W) = k ∧ δ k = l := by
    intro a
    have h1 : s (f ⟨a.1.1, a.2⟩ : W) = k := (f ⟨a.1.1, a.2⟩).2
    have h2 : π (p a.1.1) = k := a.2
    have h3 : δ (π (p a.1.1)) = l := a.1.2
    exact ⟨h1, h2 ▸ h3⟩
  refine Emb.ofStrictMono (fun a => ⟨⟨(f ⟨a.1.1, a.2⟩ : W), ?_⟩, ?_⟩) ?_
  · show δ (s _) = l
    rw [(mem a).1]; exact (mem a).2
  · exact (mem a).1
  · intro a a' h
    exact f.strictMono (show (⟨a.1.1, a.2⟩ : p ⁻¹' (π ⁻¹' {k})) < ⟨a'.1.1, a'.2⟩ from h)

end Valid

/-! ## Lemma 24.10 (⇒) -/

section Core

variable {Y : Type u} {W : Type v} [LinearOrder Y] [LinearOrder W]
  {I J : Type} [LinearOrder I] [LinearOrder J]

/-- The step of Lemma 24.10 (⇒): the last piece (indexed by `last`, the maximum of `L`) is
re-embedded, by CI, into a single slot `js`, above the images of all earlier pieces. -/
theorem last_piece [Finite J] (p : Y → I) (hp : Monotone p) (hci : ∀ i, CutIndec (p ⁻¹' {i}))
    (s : W → J) (hs : Monotone s) (e : Y → W) (he : StrictMono e) (L : Set I) (last : I)
    (hlastL : last ∈ L) (hmax : ∀ i ∈ L, i ≤ last) (T : Set W) (jt : J)
    (hT : ∀ y, p y ∈ L → e y ∈ T) (hTj : ∀ w ∈ T, s w ≤ jt) :
    ∃ (js : J) (f2 : (p ⁻¹' {last}) → W), StrictMono f2 ∧ js ≤ jt ∧
      (∀ y, f2 y ∈ T ∧ s (f2 y) = js) ∧
      ∀ y', p y' ∈ L → p y' ≠ last → s (e y') ≤ js ∧ ∀ y, e y' < f2 y := by
  classical
  by_cases hne : (p ⁻¹' {last}).Nonempty
  swap
  · exact ⟨jt, fun y => absurd ⟨y.1, y.2⟩ hne, fun y => absurd ⟨y.1, y.2⟩ hne, le_rfl,
      fun y => absurd ⟨y.1, y.2⟩ hne,
      fun y' hy' _ => ⟨hTj _ (hT y' hy'), fun y => absurd ⟨y.1, y.2⟩ hne⟩⟩
  obtain ⟨y0, hy0⟩ := hne
  let U : J → Set Y := fun j => {y | p y = last ∧ j ≤ s (e y)}
  let C : Set J := {j | Emb (p ⁻¹' {last}) (U j)}
  have : Nonempty J := ⟨jt⟩
  obtain ⟨j0, hj0⟩ := Finite.exists_min (fun j : J => j)
  have hC : C.Nonempty := ⟨j0, emb_of_subset (fun y hy => ⟨hy, hj0 _⟩)⟩
  obtain ⟨js, hjsC, hjsmax⟩ := Set.exists_max_image C id (Set.toFinite C) hC
  obtain ⟨h0⟩ := hjsC
  let D : Set (p ⁻¹' {last}) := {y | s (e (h0 y)) ≤ js}
  have hD : IsLowerSet D := fun a b hba ha =>
    le_trans (hs (he.monotone (h0.monotone hba))) ha
  rcases hci last D hD with hg | hg
  · obtain ⟨g⟩ := hg
    let f2 : (p ⁻¹' {last}) → W := fun y => e (h0 (g y).1)
    have hf2 : StrictMono f2 := fun a b hab => he (h0.strictMono (g.strictMono hab))
    have hsf2 : ∀ y, s (f2 y) = js := fun y => le_antisymm (g y).2 (h0 (g y).1).2.2
    have hpf2 : ∀ y, p (h0 (g y).1 : Y) = last := fun y => (h0 (g y).1).2.1
    refine ⟨js, f2, hf2, ?_, fun y => ⟨hT _ ((hpf2 y).symm ▸ hlastL), hsf2 y⟩, ?_⟩
    · rw [← hsf2 ⟨y0, hy0⟩]; exact hTj _ (hT _ ((hpf2 _).symm ▸ hlastL))
    · intro y' hy'L hy'ne
      have hlt : ∀ y, y' < (h0 (g y).1 : Y) := by
        intro y
        by_contra hc
        have := hp (not_lt.1 hc)
        rw [hpf2] at this
        exact hy'ne (le_antisymm (hmax _ hy'L) this)
      refine ⟨?_, fun y => he (hlt y)⟩
      rw [← hsf2 ⟨y0, hy0⟩]
      exact hs (he (hlt _)).le
  · obtain ⟨g⟩ := hg
    exfalso
    let V : Set J := Set.range (fun y : (p ⁻¹' {last}) => s (e (h0 (g y).1)))
    obtain ⟨j', ⟨y1, rfl⟩, hj'min⟩ :=
      Set.exists_min_image V id (Set.toFinite V) ⟨_, ⟨⟨y0, hy0⟩, rfl⟩⟩
    have hgt : js < s (e (h0 (g y1).1)) := not_le.1 (g y1).2
    have hmem : s (e (h0 (g y1).1)) ∈ C :=
      Emb.ofStrictMono (fun y => ⟨(h0 (g y).1 : Y), (h0 (g y).1).2.1, hj'min _ ⟨y, rfl⟩⟩)
        (fun a b hab => h0.strictMono (g.strictMono hab))
    exact absurd (hjsmax _ hmem) (not_le.2 hgt)

/-- The induction of Lemma 24.10 (⇒), over the pieces indexed by a lower set `L` of `I`, with
target restricted to a set `T` whose slots are `≤ jt`. -/
theorem word_core [Finite I] [Finite J] (p : Y → I) (hp : Monotone p)
    (hci : ∀ i, CutIndec (p ⁻¹' {i})) (s : W → J) (hs : Monotone s) (e : Y → W)
    (he : StrictMono e) : ∀ (n : ℕ) (L : Set I), IsLowerSet L → Nat.card L = n →
      ∀ (T : Set W) (jt : J), (∀ y, p y ∈ L → e y ∈ T) → (∀ w ∈ T, s w ≤ jt) →
      ∃ π : I → J, Monotone π ∧ (∀ i, π i ≤ jt) ∧
        ∀ j, Emb (p ⁻¹' (L ∩ π ⁻¹' {j})) ((T ∩ s ⁻¹' {j} : Set W)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro L _ hL T jt _ _
    have hE : IsEmpty L := by
      rcases Nat.card_eq_zero.1 hL with h | h
      · exact h
      · exact absurd h (not_infinite_iff_finite.2 inferInstance)
    refine ⟨fun _ => jt, monotone_const, fun _ => le_rfl, fun j => ?_⟩
    have : IsEmpty (p ⁻¹' (L ∩ (fun _ => jt) ⁻¹' {j})) := ⟨fun y => hE.false ⟨p y.1, y.2.1⟩⟩
    exact Emb.of_isEmpty
  | succ n ih =>
    intro L hL hcard T jt hT hTj
    have hLne : Nonempty L := (Nat.card_pos_iff.1 (by omega)).1
    obtain ⟨⟨last, hlastL⟩, hmax⟩ := Finite.exists_max (fun x : L => (x : I))
    have hmax' : ∀ i ∈ L, i ≤ last := fun i hi => hmax ⟨i, hi⟩
    let L' : Set I := L \ {last}
    have hL' : IsLowerSet L' := by
      intro a b hba ⟨haL, hane⟩
      refine ⟨hL hba haL, fun hb => hane ?_⟩
      have hb' : b = last := hb
      exact le_antisymm (hmax' a haL) (hb' ▸ hba)
    have hcard' : Nat.card L' = n := by
      rw [Nat.card_coe_set_eq] at hcard ⊢
      rw [Set.ncard_sdiff_singleton_of_mem hlastL, hcard]; rfl
    obtain ⟨js, f2, hf2, hjs, hf2T, hrest⟩ :=
      last_piece p hp hci s hs e he L last hlastL hmax' T jt hT hTj
    let T' : Set W := {w | w ∈ T ∧ s w ≤ js ∧ ∀ y, w < f2 y}
    have hT' : ∀ y, p y ∈ L' → e y ∈ T' := fun y hy =>
      ⟨hT y hy.1, (hrest y hy.1 hy.2).1, (hrest y hy.1 hy.2).2⟩
    obtain ⟨π', hπ'm, hπ'le, hπ'emb⟩ := ih L' hL' hcard' T' js hT' (fun w hw => hw.2.1)
    let π : I → J := fun i => if i ∈ L' then π' i else js
    have hπin : ∀ i ∈ L', π i = π' i := fun i hi => by simp [π, hi]
    have hπout : ∀ i, i ∉ L' → π i = js := fun i hi => by simp [π, hi]
    refine ⟨π, ?_, ?_, fun j => ?_⟩
    · intro a b hab
      by_cases hb : b ∈ L'
      · rw [hπin a (hL' hab hb), hπin b hb]; exact hπ'm hab
      · rw [hπout b hb]
        by_cases ha : a ∈ L'
        · rw [hπin a ha]; exact hπ'le a
        · rw [hπout a ha]
    · intro i
      by_cases hi : i ∈ L'
      · rw [hπin i hi]; exact (hπ'le i).trans hjs
      · rw [hπout i hi]; exact hjs
    · by_cases hj : j = js
      · rw [hj]
        obtain ⟨f1⟩ := hπ'emb js
        have hlast : ∀ y : (p ⁻¹' (L ∩ π ⁻¹' {js})), p y.1 ∉ L' → p y.1 = last := by
          intro y h
          by_contra hc
          exact h ⟨y.2.1, hc⟩
        have hin : ∀ y : (p ⁻¹' (L ∩ π ⁻¹' {js})), ∀ h : p y.1 ∈ L',
            y.1 ∈ p ⁻¹' (L' ∩ π' ⁻¹' {js}) := by
          intro y h
          refine ⟨h, ?_⟩
          have := y.2.2
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at this ⊢
          rw [← hπin _ h]; exact this
        let G : (p ⁻¹' (L ∩ π ⁻¹' {js})) → ((T ∩ s ⁻¹' {js} : Set W)) := fun y =>
          if h : p y.1 ∈ L' then
            ⟨(f1 ⟨y.1, hin y h⟩).1, (f1 ⟨y.1, hin y h⟩).2.1.1, (f1 ⟨y.1, hin y h⟩).2.2⟩
          else ⟨f2 ⟨y.1, hlast y h⟩, (hf2T _).1, (hf2T _).2⟩
        refine Emb.ofStrictMono G fun a b hab => ?_
        by_cases ha : p a.1 ∈ L' <;> by_cases hb : p b.1 ∈ L'
        · simp only [G, ha, hb, ↓reduceDIte]
          exact f1.strictMono (show (⟨a.1, hin a ha⟩ : p ⁻¹' (L' ∩ π' ⁻¹' {js})) < ⟨b.1, hin b hb⟩
            from hab)
        · simp only [G, ha, hb, ↓reduceDIte]
          exact Subtype.mk_lt_mk.2 ((f1 ⟨a.1, hin a ha⟩).2.1.2.2 _)
        · exfalso
          have h1 := hp (le_of_lt hab)
          rw [hlast a ha] at h1
          exact hb.2 (le_antisymm (hmax' _ hb.1) h1)
        · simp only [G, ha, hb, ↓reduceDIte]
          exact Subtype.mk_lt_mk.2 (hf2 (show (⟨a.1, hlast a ha⟩ : p ⁻¹' {last}) < ⟨b.1, hlast b hb⟩
            from hab))
      · obtain ⟨f⟩ := hπ'emb j
        have hsub : p ⁻¹' (L ∩ π ⁻¹' {j}) ⊆ p ⁻¹' (L' ∩ π' ⁻¹' {j}) := by
          intro y ⟨hyL, hyj⟩
          have hyj' : π (p y) = j := hyj
          by_cases h : p y ∈ L'
          · refine ⟨h, ?_⟩
            show π' (p y) = j
            rw [← hπin _ h]; exact hyj'
          · exact absurd (hyj'.symm.trans (hπout _ h)) hj
        exact (emb_of_subset hsub).trans ((Emb.of f).trans
          (emb_of_subset (fun w hw => ⟨hw.1.1, hw.2⟩)))

/-- **Lemma 24.10 (⇒)** (word embedding; ZFC). If `(Y, p)` is a CI-word and `(W, s)` is a
partitioned order with finite nonempty index set, every embedding `Y ≤ W` yields a valid map. -/
theorem word_emb [Finite I] [Finite J] [Nonempty J] (p : Y → I) (hp : Monotone p)
    (hci : ∀ i, CutIndec (p ⁻¹' {i})) (s : W → J) (hs : Monotone s) (h : Emb Y W) :
    ∃ π, Valid p s π := by
  obtain ⟨e⟩ := h
  obtain ⟨jt, hjt⟩ := Finite.exists_max (fun j : J => j)
  obtain ⟨π, hπm, -, hπ⟩ := word_core p hp hci s hs e e.strictMono _ Set.univ isLowerSet_univ
    rfl Set.univ jt (fun _ _ => trivial) (fun w _ => hjt _)
  refine ⟨π, hπm, fun j => ?_⟩
  have := hπ j
  rwa [Set.univ_inter, Set.univ_inter] at this

/-- **Lemma 24.10** (word embedding; ZFC): `Y ≤ W` iff a valid map exists. -/
theorem word_emb_iff [Finite I] [Finite J] [Nonempty J] (p : Y → I) (hp : Monotone p)
    (hci : ∀ i, CutIndec (p ⁻¹' {i})) (s : W → J) (hs : Monotone s) :
    Emb Y W ↔ ∃ π, Valid p s π :=
  ⟨word_emb p hp hci s hs, fun ⟨_, h⟩ => h.emb hp hs⟩

end Core

/-! ## Slot-wise sums of partitioned orders -/

section Slots

/-- Case analysis on a lexicographic sum. -/
@[elab_as_elim] theorem lexSum_ind {α : Type u} {β : Type v} {P : α ⊕ₗ β → Prop} (z : α ⊕ₗ β)
    (hl : ∀ a, P (toLex (inl a))) (hr : ∀ b, P (toLex (inr b))) : P z := by
  rcases z with a | b
  · exact hl a
  · exact hr b

/-- Slot-wise map of a lexicographic sum: `inl a ↦ inl (f a)`, `inr b ↦ inr (g b)`. -/
def lmap {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} (f : α → γ) (g : β → δ)
    (z : α ⊕ₗ β) : γ ⊕ₗ δ :=
  toLex (Sum.map f g (ofLex z))

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

theorem lexSum_cases (z : α ⊕ₗ β) : (∃ a, z = toLex (inl a)) ∨ ∃ b, z = toLex (inr b) := by
  induction z using lexSum_ind with
  | hl a => exact Or.inl ⟨a, rfl⟩
  | hr b => exact Or.inr ⟨b, rfl⟩

instance instFiniteLexSum [Finite α] [Finite β] : Finite (α ⊕ₗ β) :=
  inferInstanceAs (Finite (α ⊕ β))

@[simp] theorem lmap_inl (f : α → γ) (g : β → δ) (a : α) :
    lmap f g (toLex (inl a)) = toLex (inl (f a)) := rfl

@[simp] theorem lmap_inr (f : α → γ) (g : β → δ) (b : β) :
    lmap f g (toLex (inr b)) = toLex (inr (g b)) := rfl

theorem lmap_mono [Preorder α] [Preorder β] [Preorder γ] [Preorder δ] {f : α → γ} {g : β → δ}
    (hf : Monotone f) (hg : Monotone g) : Monotone (lmap f g) := by
  intro z z' h
  induction z using lexSum_ind with
  | hl a =>
    induction z' using lexSum_ind with
    | hl a' => exact Sum.Lex.inl_le_inl_iff.2 (hf (Sum.Lex.inl_le_inl_iff.1 h))
    | hr b' => exact Sum.Lex.inl_le_inr _ _
  | hr b =>
    induction z' using lexSum_ind with
    | hl a' => exact absurd h Sum.Lex.not_inr_le_inl
    | hr b' => exact Sum.Lex.inr_le_inr_iff.2 (hg (Sum.Lex.inr_le_inr_iff.1 h))

variable [LinearOrder α] [LinearOrder β]

theorem emb_fib_inl {K K' : Type} (q : α → K) (r : β → K') (k : K) :
    Emb (lmap q r ⁻¹' {toLex (inl k)}) (q ⁻¹' {k}) := by
  refine emb_of_lift (fun z => z.1) (fun _ _ h => h)
    (fun x : (q ⁻¹' {k}) => (toLex (inl x.1) : α ⊕ₗ β)) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)
    (fun z => ?_)
  obtain ⟨z, hz⟩ := z
  induction z using lexSum_ind with
  | hl a =>
    simp only [Set.mem_preimage, lmap_inl, Set.mem_singleton_iff] at hz
    exact ⟨⟨a, Sum.inl_injective (toLex.injective hz)⟩, rfl⟩
  | hr b =>
    simp only [Set.mem_preimage, lmap_inr, Set.mem_singleton_iff] at hz
    exact absurd (toLex.injective hz) Sum.inr_ne_inl

theorem emb_fib_inl' {K K' : Type} (q : α → K) (r : β → K') (k : K) :
    Emb (q ⁻¹' {k}) (lmap q r ⁻¹' {toLex (inl k)}) :=
  Emb.ofStrictMono (fun x => ⟨toLex (inl x.1), by
    simp only [Set.mem_preimage, lmap_inl, Set.mem_singleton_iff]
    rw [show q x.1 = k from x.2]⟩) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)

theorem emb_fib_inr {K K' : Type} (q : α → K) (r : β → K') (k : K') :
    Emb (lmap q r ⁻¹' {toLex (inr k)}) (r ⁻¹' {k}) := by
  refine emb_of_lift (fun z => z.1) (fun _ _ h => h)
    (fun x : (r ⁻¹' {k}) => (toLex (inr x.1) : α ⊕ₗ β)) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)
    (fun z => ?_)
  obtain ⟨z, hz⟩ := z
  induction z using lexSum_ind with
  | hl a =>
    simp only [Set.mem_preimage, lmap_inl, Set.mem_singleton_iff] at hz
    exact absurd (toLex.injective hz) Sum.inl_ne_inr
  | hr b =>
    simp only [Set.mem_preimage, lmap_inr, Set.mem_singleton_iff] at hz
    exact ⟨⟨b, Sum.inr_injective (toLex.injective hz)⟩, rfl⟩

theorem emb_fib_inr' {K K' : Type} (q : α → K) (r : β → K') (k : K') :
    Emb (r ⁻¹' {k}) (lmap q r ⁻¹' {toLex (inr k)}) :=
  Emb.ofStrictMono (fun x => ⟨toLex (inr x.1), by
    simp only [Set.mem_preimage, lmap_inr, Set.mem_singleton_iff]
    rw [show r x.1 = k from x.2]⟩) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)

omit [LinearOrder α] [LinearOrder β] in
theorem lmap_lmap {K K' L L' : Type} (q : α → K) (r : β → K') (f : K → L) (g : K' → L')
    (z : α ⊕ₗ β) : lmap f g (lmap q r z) = lmap (f ∘ q) (g ∘ r) z := by
  induction z using lexSum_ind <;> rfl

/-- Slot-wise sums of valid maps are valid. -/
theorem Valid.sum {α' : Type w} {β' : Type x} [LinearOrder α'] [LinearOrder β']
    {K K' L L' : Type} [LinearOrder K] [LinearOrder K'] [LinearOrder L] [LinearOrder L']
    {q : α → K} {r : β → K'} {q' : α' → L} {r' : β' → L'} {f : K → L} {g : K' → L'}
    (hq : Valid q q' f) (hr : Valid r r' g) : Valid (lmap q r) (lmap q' r') (lmap f g) := by
  refine ⟨lmap_mono hq.1 hr.1, fun z => ?_⟩
  have hset : lmap q r ⁻¹' (lmap f g ⁻¹' {z}) = lmap (f ∘ q) (g ∘ r) ⁻¹' {z} := by
    ext y; simp only [Set.mem_preimage, lmap_lmap]
  rw [hset]
  induction z using lexSum_ind with
  | hl l => exact (emb_fib_inl _ _ l).trans ((hq.2 l).trans (emb_fib_inl' _ _ l))
  | hr l => exact (emb_fib_inr _ _ l).trans ((hr.2 l).trans (emb_fib_inr' _ _ l))

end Slots

/-! ## Closure facts -/

section Closure

open Laver

/-- An order partitioned into finitely many scattered convex pieces is scattered. -/
theorem scattered_of_partition {W : Type u} [LinearOrder W] {J : Type} [LinearOrder J]
    [Finite J] (s : W → J) (hs : Monotone s) (h : ∀ j, Scattered (s ⁻¹' {j})) : Scattered W := by
  have hfst : Monotone (fun z : (Σₗ j, (s ⁻¹' {j})) => (ofLex z).1) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨i, a⟩ := a
      obtain ⟨i', b⟩ := b
      rcases hlt with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h.le
      · exact le_rfl
  have e : Emb W (Σₗ j, (s ⁻¹' {j})) :=
    emb_of_fibres s (fun z => (ofLex z).1) hfst hs (fun j =>
      Emb.ofStrictMono (fun w => ⟨toLex ⟨j, w⟩, rfl⟩) (fun _ _ h => Sigma.Lex.right _ _ h))
  exact (scattered_sigma scattered_of_finite h).of_emb e

/-- A sum of two σ-scattered orders is σ-scattered. -/
theorem sigmaScattered_sum {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (hA : SigmaScattered A) (hB : SigmaScattered B) : SigmaScattered (A ⊕ₗ B) := by
  obtain ⟨S, hS, hSs⟩ := hA
  obtain ⟨T, hT, hTs⟩ := hB
  refine ⟨fun n => {z | Sum.elim (· ∈ S n) (· ∈ T n) (ofLex z)}, ?_, fun n => ?_⟩
  · ext z
    simp only [Set.mem_iUnion,  Set.mem_univ, iff_true]
    induction z using lexSum_ind with
    | hl a =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ a)
      exact ⟨n, hn⟩
    | hr b =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hT ▸ Set.mem_univ b)
      exact ⟨n, hn⟩
  · let U : Set (A ⊕ₗ B) := {z | Sum.elim (· ∈ S n) (· ∈ T n) (ofLex z)}
    let s : U → Bool := fun z => (ofLex z.1).isRight
    have hs : Monotone s := by
      rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
      change z ≤ z' at h
      induction z using lexSum_ind with
      | hl a => exact Bool.false_le _
      | hr b =>
        induction z' using lexSum_ind with
        | hl a' => exact absurd h Sum.Lex.not_inr_le_inl
        | hr b' => exact le_rfl
    refine scattered_of_partition s hs (fun j => ?_)
    cases j
    · refine (hSs n).of_emb (emb_of_lift (fun z => z.1.1) (fun _ _ h => h)
        (fun a : S n => (toLex (inl a.1) : A ⊕ₗ B)) (fun _ _ h => Sum.Lex.inl_lt_inl_iff.2 h)
        (fun z => ?_))
      obtain ⟨⟨z, hz⟩, hzs⟩ := z
      induction z using lexSum_ind with
      | hl a => exact ⟨⟨a, hz⟩, rfl⟩
      | hr b => exact absurd hzs (by simp [s])
    · refine (hTs n).of_emb (emb_of_lift (fun z => z.1.1) (fun _ _ h => h)
        (fun b : T n => (toLex (inr b.1) : A ⊕ₗ B)) (fun _ _ h => Sum.Lex.inr_lt_inr_iff.2 h)
        (fun z => ?_))
      obtain ⟨⟨z, hz⟩, hzs⟩ := z
      induction z using lexSum_ind with
      | hl a => exact absurd hzs (by simp [s])
      | hr b => exact ⟨⟨b, hz⟩, rfl⟩

end Closure

/-! ## Σ-words and CI-words -/

section Words

/-- The fibres of the index map of a Σ-word are its blocks (up to `≡`). -/
theorem sigmaWord_fibre_equi {I : Type} [LinearOrder I] (A : I → Type u)
    [∀ i, LinearOrder (A i)] (i : I) :
    Equi ((fun z : (Σₗ i, A i) => (ofLex z).1) ⁻¹' {i}) (A i) := by
  refine ⟨emb_of_lift (fun z => z.1) (fun _ _ h => h) (fun a : A i => toLex (⟨i, a⟩ : Σ i, A i))
    (fun _ _ h => Sigma.Lex.right _ _ h) (fun z => ?_),
    Emb.ofStrictMono (fun a => ⟨toLex ⟨i, a⟩, rfl⟩) (fun _ _ h => Sigma.Lex.right _ _ h)⟩
  obtain ⟨⟨k, a⟩, hk⟩ := z
  have hk' : k = i := hk
  subst hk'
  exact ⟨a, rfl⟩

theorem sigmaWord_mono {I : Type} [LinearOrder I] (A : I → Type u) [∀ i, LinearOrder (A i)] :
    Monotone (fun z : (Σₗ i, A i) => (ofLex z).1) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨i, a⟩ := a
    obtain ⟨i', b⟩ := b
    rcases hlt with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h.le
    · exact le_rfl

/-- `Y` is `≡` a CI-word (a finite sum of `CutIndec` orders); this is the class `𝔉` of 24.13. -/
def HasCIWord (Y : Type u) [LinearOrder Y] : Prop :=
  ∃ (Y' : Type u) (_ : LinearOrder Y') (I : Type) (_ : LinearOrder I) (_ : Finite I)
    (p : Y' → I), Monotone p ∧ (∀ i, CutIndec (p ⁻¹' {i})) ∧ Equi Y' Y

/-- Every σ-scattered order is `≡` a CI-word (from Lean `lav_dec`). -/
theorem hasCIWord_of_sigmaScattered {Y : Type u} [LinearOrder Y] (h : Laver.SigmaScattered Y) :
    HasCIWord Y := by
  obtain ⟨n, X, _, e, hX⟩ := lav_dec Y h
  exact ⟨Σₗ i, X i, inferInstance, Fin n, inferInstance, inferInstance, fun z => (ofLex z).1,
    sigmaWord_mono X, fun i => (hX i).2.1.of_equi (sigmaWord_fibre_equi X i).symm, e.symm⟩

theorem HasCIWord.of_equi {Y : Type u} {Z : Type u} [LinearOrder Y] [LinearOrder Z]
    (h : HasCIWord Y) (e : Equi Y Z) : HasCIWord Z := by
  obtain ⟨Y', _, I, _, _, p, hp, hci, e'⟩ := h
  exact ⟨Y', inferInstance, I, inferInstance, inferInstance, p, hp, hci, e'.trans e⟩

/-- 24.13: a right-indecomposable order is CI (hence lies in `𝔉`). -/
theorem cutIndec_of_rightIndec {Z : Type u} [LinearOrder Z] (h : RightIndec Z) : CutIndec Z := by
  intro D hD
  by_cases hc : (Dᶜ).Nonempty
  · exact Or.inr (h _ hD.compl hc)
  · refine Or.inl (Emb.ofStrictMono (fun z => ⟨z, ?_⟩) (fun _ _ h => h))
    by_contra hz
    exact hc ⟨z, hz⟩

/-- Mirror: a left-indecomposable order is CI. -/
theorem cutIndec_of_leftIndec {Z : Type u} [LinearOrder Z] (h : LeftIndec Z) : CutIndec Z := by
  intro D hD
  by_cases hc : D.Nonempty
  · exact Or.inl (h _ hD hc)
  · refine Or.inr (Emb.ofStrictMono (fun z => ⟨z, fun hz => hc ⟨z, hz⟩⟩) (fun _ _ h => h))

/-- 24.13: a CI order is in `𝔉`. -/
theorem hasCIWord_of_cutIndec {Z : Type u} [LinearOrder Z] (h : CutIndec Z) : HasCIWord Z := by
  refine ⟨Z, inferInstance, Unit, inferInstance, inferInstance, fun _ => (), monotone_const,
    fun _ => h.of_equi ⟨Emb.ofStrictMono (fun z => ⟨z, rfl⟩) (fun _ _ h => h), ?_⟩, Equi.refl Z⟩
  exact Emb.ofStrictMono (fun z => z.1) (fun _ _ h => h)

end Words

/-! ### Lemma 24.10 for Σ-words -/

section SigmaForm

variable {I J : Type} [LinearOrder I] [LinearOrder J] (Y : I → Type u) [∀ i, LinearOrder (Y i)]

/-- The strictly monotone inclusion of a sub-Σ-word. -/
theorem strictMono_subSigma (P : I → Prop) :
    StrictMono (fun z : (Σₗ i : {i // P i}, Y i.1) => (toLex (⟨z.1.1, z.2⟩ : Σ i, Y i))) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨i', hi'⟩, a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Sigma.Lex.left _ _ h
  · exact Sigma.Lex.right _ _ h

omit [LinearOrder J] in
/-- The `π`-fibre of a Σ-word is the sub-Σ-word over `π⁻¹{j}` (up to `≡`). -/
theorem sigmaWord_preimage_equi (π : I → J) (j : J) :
    Equi ((fun z : (Σₗ i, Y i) => (ofLex z).1) ⁻¹' (π ⁻¹' {j}))
      (Σₗ i : {i // π i = j}, Y i.1) := by
  refine ⟨emb_of_lift (fun z => z.1) (fun _ _ h => h) _ (strictMono_subSigma Y _) (fun z => ?_),
    Emb.ofStrictMono (fun z => ⟨toLex ⟨z.1.1, z.2⟩, z.1.2⟩)
      (fun _ _ h => strictMono_subSigma Y (fun i => π i = j) h)⟩
  obtain ⟨⟨i, a⟩, hi⟩ := z
  exact ⟨toLex ⟨⟨i, hi⟩, a⟩, rfl⟩

/-- **Lemma 24.10** (word embedding; ZFC), in the form of the report. For a CI-word
`Y = Σ_{i∈I} Y_i` and `Z = Σ_{j∈J} Z_j` (`I, J` finite, `J` nonempty): `Y ≤ Z` iff there is a
non-decreasing `π : I → J` with `Σ_{π i = j} Y_i ≤ Z_j` for all `j`. -/
theorem word_emb_sigma_iff [Finite I] [Finite J] [Nonempty J] (hY : ∀ i, CutIndec (Y i))
    (Z : J → Type v) [∀ j, LinearOrder (Z j)] :
    Emb (Σₗ i, Y i) (Σₗ j, Z j) ↔
      ∃ π : I → J, Monotone π ∧ ∀ j, Emb (Σₗ i : {i // π i = j}, Y i.1) (Z j) := by
  rw [word_emb_iff (fun z : (Σₗ i, Y i) => (ofLex z).1) (sigmaWord_mono Y)
    (fun i => (hY i).of_equi (sigmaWord_fibre_equi Y i).symm)
    (fun z : (Σₗ j, Z j) => (ofLex z).1) (sigmaWord_mono Z)]
  refine ⟨fun ⟨π, hπ, h⟩ => ⟨π, hπ, fun j => ?_⟩, fun ⟨π, hπ, h⟩ => ⟨π, hπ, fun j => ?_⟩⟩
  · exact (sigmaWord_preimage_equi Y π j).2.trans ((h j).trans (sigmaWord_fibre_equi Z j).1)
  · exact (sigmaWord_preimage_equi Y π j).1.trans ((h j).trans (sigmaWord_fibre_equi Z j).2)

end SigmaForm

end LOEmb.Round18
