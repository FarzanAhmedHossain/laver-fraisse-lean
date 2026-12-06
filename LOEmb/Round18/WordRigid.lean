import LOEmb.Round18.Word

/-!
# Round 18: minimal CI-words and Lemma 24.11

* `MinWord p`: the CI-word `(Y, p)` has the least number of pieces among all CI-words `≡ Y`.
* `exists_minWord`: every order in `𝔉` (`HasCIWord`) is `≡` a minimal CI-word.
* `no_collapse`: in a minimal CI-word no run `[u, v]` (`u < v`) embeds into one of its own
  pieces.
* `rigid` (**Lemma 24.11**, abstract form) and `rigid_of_valid` (**Lemma 24.11**): a valid map
  `ν` from a minimal CI-word `(Y, p)` into a target `(W, s)` that contains the pieces of `Y`
  at slots `ι i` (`Good p s ι`) and is scattered elsewhere fixes every non-scattered piece:
  `ν j = ι j` and `ν⁻¹(ι j) = {j}`.
* `Good.base`, `Good.right`, `Good.left`: adding scattered slots at either end.
-/

set_option linter.style.numericProjections false

universe u v w

namespace LOEmb.Round18

open LOEmb LOEmb.Round16 Sum

section Min

variable {Y : Type u} [LinearOrder Y] {I : Type} [LinearOrder I]

/-- `(Y, p)` is a minimal CI-word: every CI-word `≡ Y` has at least as many pieces. -/
def MinWord (_p : Y → I) : Prop :=
  ∀ (Y' : Type u) [LinearOrder Y'] (I' : Type) [LinearOrder I'] [Finite I'] (p' : Y' → I'),
    Monotone p' → (∀ i, CutIndec (p' ⁻¹' {i})) → Equi Y' Y → Nat.card I ≤ Nat.card I'

/-- Minimal CI-words exist for every order in `𝔉`. -/
theorem exists_minWord (Y : Type u) [LinearOrder Y] (h : HasCIWord Y) :
    ∃ (Y' : Type u) (_ : LinearOrder Y') (I : Type) (_ : LinearOrder I) (_ : Finite I)
      (p : Y' → I), Monotone p ∧ (∀ i, CutIndec (p ⁻¹' {i})) ∧ Equi Y' Y ∧ MinWord p := by
  classical
  let P : ℕ → Prop := fun n => ∃ (Y' : Type u) (_ : LinearOrder Y') (I : Type)
    (_ : LinearOrder I) (_ : Finite I) (p : Y' → I),
    Monotone p ∧ (∀ i, CutIndec (p ⁻¹' {i})) ∧ Equi Y' Y ∧ Nat.card I = n
  have hP : ∃ n, P n := by
    obtain ⟨Y', _, I, _, _, p, hp, hci, e⟩ := h
    exact ⟨_, Y', inferInstance, I, inferInstance, inferInstance, p, hp, hci, e, rfl⟩
  obtain ⟨Y', _, I, _, _, p, hp, hci, e, hn⟩ := Nat.find_spec hP
  refine ⟨Y', inferInstance, I, inferInstance, inferInstance, p, hp, hci, e, ?_⟩
  intro Y'' _ I'' _ _ p'' hp'' hci'' e''
  rw [hn]
  exact Nat.find_min' hP
    ⟨Y'', inferInstance, I'', inferInstance, inferInstance, p'', hp'', hci'', e''.trans e, rfl⟩

/-- **No collapsing runs** (proof of 24.11): in a minimal CI-word, a run `[u, v]` with `u < v`
does not embed into a piece `Y_l` with `l ∈ [u, v]`. -/
theorem no_collapse [Finite I] {p : Y → I} (hp : Monotone p) (hci : ∀ i, CutIndec (p ⁻¹' {i}))
    (hmin : MinWord p) {u v l : I} (huv : u < v) (hul : u ≤ l) (hlv : l ≤ v)
    (h : Emb (p ⁻¹' Set.Icc u v) (p ⁻¹' {l})) : False := by
  classical
  let I' : Type := {i : I // i ∉ Set.Icc u v ∨ i = l}
  let Y' : Type u := {y : Y // p y ∉ Set.Icc u v ∨ p y = l}
  let p' : Y' → I' := fun y => ⟨p y.1, y.2⟩
  have hp' : Monotone p' := fun a b hab => hp hab
  have fib : ∀ i' : I', Equi (p' ⁻¹' {i'}) (p ⁻¹' {i'.1}) := by
    intro i'
    refine ⟨Emb.ofStrictMono (fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩) (fun _ _ h => h),
      Emb.ofStrictMono (fun y => ⟨⟨y.1, ?_⟩, ?_⟩) (fun _ _ h => h)⟩
    · have : p y.1 = i'.1 := y.2
      rw [this]; exact i'.2
    · exact Subtype.ext y.2
  have hci' : ∀ i', CutIndec (p' ⁻¹' {i'}) := fun i' => (hci i'.1).of_equi (fib i').symm
  have hlI : l ∈ Set.Icc u v := ⟨hul, hlv⟩
  let coll : I → I' := fun i => if hi : i ∈ Set.Icc u v then ⟨l, Or.inr rfl⟩ else ⟨i, Or.inl hi⟩
  have coll_in : ∀ i, i ∈ Set.Icc u v → (coll i).1 = l := fun i hi => by
    show (dite _ _ _ : I').1 = l
    rw [dite_eq_left hi]
  have coll_out : ∀ i, i ∉ Set.Icc u v → (coll i).1 = i := fun i hi => by
    show (dite _ _ _ : I').1 = i
    rw [dite_eq_right hi]
  have hcoll : Monotone coll := by
    intro a b hab
    show (coll a).1 ≤ (coll b).1
    by_cases ha : a ∈ Set.Icc u v <;> by_cases hb : b ∈ Set.Icc u v
    · rw [coll_in a ha, coll_in b hb]
    · rw [coll_in a ha, coll_out b hb]
      have : v < b := by
        by_contra hc
        exact hb ⟨ha.1.trans hab, not_lt.1 hc⟩
      exact hlv.trans this.le
    · rw [coll_out a ha, coll_in b hb]
      have : a < u := by
        by_contra hc
        exact ha ⟨not_lt.1 hc, hab.trans hb.2⟩
      exact this.le.trans hul
    · rw [coll_out a ha, coll_out b hb]; exact hab
  have e1 : Emb Y Y' := by
    refine emb_of_fibres (fun y => coll (p y)) p' hp' (hcoll.comp hp) (fun i' => ?_)
    by_cases hi : i'.1 = l
    · have hsub : (fun y => coll (p y)) ⁻¹' {i'} ⊆ p ⁻¹' Set.Icc u v := by
        intro y hy
        have hy' : coll (p y) = i' := hy
        by_contra hc
        have := coll_out _ hc
        rw [hy', hi] at this
        exact hc (show p y ∈ Set.Icc u v from this ▸ hlI)
      have h2 := (fib i').2
      rw [hi] at h2
      exact (emb_of_subset hsub).trans (h.trans h2)
    · have hsub : (fun y => coll (p y)) ⁻¹' {i'} ⊆ p ⁻¹' {i'.1} := by
        intro y hy
        have hy' : coll (p y) = i' := hy
        by_cases hc : p y ∈ Set.Icc u v
        · have := coll_in _ hc
          rw [hy'] at this
          exact absurd this hi
        · have := coll_out _ hc
          rw [hy'] at this
          exact this.symm
      exact (emb_of_subset hsub).trans (fib i').2
  have hlt : Nat.card I' < Nat.card I := by
    by_cases hlu : l = u
    · exact Finite.card_subtype_lt (x := v) (by
        push Not
        exact ⟨⟨huv.le, le_rfl⟩, fun hv => (huv.ne (hlu ▸ hv.symm)).elim⟩)
    · exact Finite.card_subtype_lt (x := u) (by
        push Not
        exact ⟨⟨le_rfl, huv.le⟩, fun hu => hlu hu.symm⟩)
  exact absurd (hmin Y' I' p' hp' hci'
    ⟨Emb.ofStrictMono (fun y => y.1) (fun _ _ h => h), e1⟩) (not_le.2 hlt)

/-- **Lemma 24.11** (abstract form; ZFC). `ν : I → L` is monotone, the `ν`-fibre over a slot
`ι j` embeds into the piece `Y_j` (hA), and every piece sent outside `range ι` is scattered
(hB). Then for every non-scattered piece `Y_j`: `ν j = ι j` and `ν⁻¹(ι j) = {j}`. -/
theorem rigid [Finite I] {p : Y → I} (hp : Monotone p) (hci : ∀ i, CutIndec (p ⁻¹' {i}))
    (hmin : MinWord p) {L : Type} [LinearOrder L] {ι : I → L} (hι : StrictMono ι) {ν : I → L}
    (hν : Monotone ν) (hA : ∀ j, Emb (p ⁻¹' (ν ⁻¹' {ι j})) (p ⁻¹' {j}))
    (hB : ∀ i, (∀ j, ν i ≠ ι j) → Scattered (p ⁻¹' {i}))
    {j : I} (hj : ¬ Scattered (p ⁻¹' {j})) : ν j = ι j ∧ ∀ i, ν i = ι j → i = j := by
  classical
  have coll : ∀ a b c, a < b → a ≤ c → c ≤ b → (∀ w, a ≤ w → w ≤ b → ν w = ι c) → False := by
    intro a b c hab hac hcb hw
    refine no_collapse hp hci hmin hab hac hcb ((emb_of_subset ?_).trans (hA c))
    intro y ⟨h1, h2⟩
    exact hw _ h1 h2
  have piece : ∀ i, Emb (p ⁻¹' {i}) (p ⁻¹' (ν ⁻¹' {ν i})) := fun i =>
    emb_of_subset (fun y hy => by
      have hy' : p y = i := hy
      show ν (p y) = ν i
      rw [hy'])
  have land : ∀ i, ¬ Scattered (p ⁻¹' {i}) → ∃ i', ν i = ι i' ∧ ¬ Scattered (p ⁻¹' {i'}) := by
    intro i hi
    by_cases h : ∃ i', ν i = ι i'
    · obtain ⟨i', hi'⟩ := h
      refine ⟨i', hi', fun hs => hi (hs.of_emb ((piece i).trans ?_))⟩
      rw [hi']; exact hA i'
    · push Not at h
      exact absurd (hB i h) hi
  have up : ∀ i, ¬ Scattered (p ⁻¹' {i}) → ¬ ι i < ν i := by
    intro i0 hi0 hlt0
    let A : Set I := {i | ¬ Scattered (p ⁻¹' {i}) ∧ ι i < ν i}
    obtain ⟨m, ⟨hmS, hmlt⟩, hmax⟩ := Set.exists_max_image A id (Set.toFinite A) ⟨i0, hi0, hlt0⟩
    obtain ⟨m', hm', hm'S⟩ := land m hmS
    have hmm' : m < m' := hι.lt_iff_lt.1 (hm' ▸ hmlt)
    have hge : ι m' ≤ ν m' := hm' ▸ hν hmm'.le
    rcases hge.lt_or_eq with hlt | heq
    · exact absurd (hmax m' ⟨hm'S, hlt⟩) (not_le.2 hmm')
    · exact coll m m' m' hmm' hmm'.le le_rfl (fun w h1 h2 =>
        le_antisymm (heq ▸ hν h2) (hm' ▸ hν h1))
  have down : ∀ i, ¬ Scattered (p ⁻¹' {i}) → ¬ ν i < ι i := by
    intro i0 hi0 hlt0
    let A : Set I := {i | ¬ Scattered (p ⁻¹' {i}) ∧ ν i < ι i}
    obtain ⟨m, ⟨hmS, hmlt⟩, hmin'⟩ := Set.exists_min_image A id (Set.toFinite A) ⟨i0, hi0, hlt0⟩
    obtain ⟨m', hm', hm'S⟩ := land m hmS
    have hm'm : m' < m := hι.lt_iff_lt.1 (hm' ▸ hmlt)
    have hle : ν m' ≤ ι m' := hm' ▸ hν hm'm.le
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd (hmin' m' ⟨hm'S, hlt⟩) (not_le.2 hm'm)
    · exact coll m' m m' hm'm le_rfl hm'm.le (fun w h1 h2 =>
        le_antisymm (hm' ▸ hν h2) (heq ▸ hν h1))
  have hfix : ν j = ι j := le_antisymm (not_lt.1 (up j hj)) (not_lt.1 (down j hj))
  refine ⟨hfix, fun i hi => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact coll i j j hij hij.le le_rfl (fun w h1 h2 =>
      le_antisymm (hfix ▸ hν h2) (hi ▸ hν h1))
  · exact coll j i j hji le_rfl hji.le (fun w h1 h2 =>
      le_antisymm (hi ▸ hν h2) (hfix ▸ hν h1))

end Min

section Good

variable {Y : Type u} [LinearOrder Y] {W : Type v} [LinearOrder W] {I L : Type}
  [LinearOrder I] [LinearOrder L]

/-- The target `(W, s)` contains the pieces of `(Y, p)` at the slots `ι i` (up to `≤`), and all
other slots are scattered. -/
def Good (p : Y → I) (s : W → L) (ι : I → L) : Prop :=
  (∀ j, Emb (s ⁻¹' {ι j}) (p ⁻¹' {j})) ∧ ∀ l, (∀ j, l ≠ ι j) → Scattered (s ⁻¹' {l})

omit [LinearOrder I] in
theorem Good.base (p : Y → I) : Good p p id :=
  ⟨fun _ => Emb.refl _, fun l hl => absurd rfl (hl l)⟩

omit [LinearOrder I] [LinearOrder L] in
theorem Good.right {p : Y → I} {s : W → L} {ι : I → L} (hG : Good p s ι) {T : Type w}
    [LinearOrder T] (hT : Scattered T) :
    Good p (lmap s (fun _ : T => ())) (fun i => toLex (inl (ι i))) := by
  refine ⟨fun j => (emb_fib_inl _ _ (ι j)).trans (hG.1 j), fun z hz => ?_⟩
  induction z using lexSum_ind with
  | hl l =>
    refine (hG.2 l (fun j hj => hz j (by rw [hj]))).of_emb (emb_fib_inl _ _ l)
  | hr b =>
    exact hT.of_emb ((emb_fib_inr _ _ b).trans
      (Emb.ofStrictMono (fun t => t.1) (fun _ _ h => h)))

omit [LinearOrder I] [LinearOrder L] in
theorem Good.left {p : Y → I} {s : W → L} {ι : I → L} (hG : Good p s ι) {S : Type w}
    [LinearOrder S] (hS : Scattered S) :
    Good p (lmap (fun _ : S => ()) s) (fun i => toLex (inr (ι i))) := by
  refine ⟨fun j => (emb_fib_inr _ _ (ι j)).trans (hG.1 j), fun z hz => ?_⟩
  induction z using lexSum_ind with
  | hl b =>
    exact hS.of_emb ((emb_fib_inl _ _ b).trans
      (Emb.ofStrictMono (fun t => t.1) (fun _ _ h => h)))
  | hr l =>
    refine (hG.2 l (fun j hj => hz j (by rw [hj]))).of_emb (emb_fib_inr _ _ l)

/-- **Lemma 24.11** (ZFC). Let `(Y, p)` be a minimal CI-word and `ν` valid from it into a
target `(W, s)` with `Good p s ι` (the pieces `Y_i` at slots `ι i`, scattered slots elsewhere).
Then every non-scattered piece `Y_j` has `ν j = ι j` and `ν⁻¹(ι j) = {j}`. -/
theorem rigid_of_valid [Finite I] {p : Y → I} (hp : Monotone p)
    (hci : ∀ i, CutIndec (p ⁻¹' {i})) (hmin : MinWord p) {s : W → L} {ι : I → L}
    (hι : StrictMono ι) (hG : Good p s ι) {ν : I → L} (hν : Valid p s ν) {j : I}
    (hj : ¬ Scattered (p ⁻¹' {j})) : ν j = ι j ∧ ∀ i, ν i = ι j → i = j := by
  refine rigid hp hci hmin hι hν.1 (fun j => (hν.2 (ι j)).trans (hG.1 j)) (fun i hi => ?_) hj
  refine (hG.2 _ hi).of_emb ((emb_of_subset (fun y hy => ?_)).trans (hν.2 (ν i)))
  have hy' : p y = i := hy
  show ν (p y) = ν i
  rw [hy']

end Good

end LOEmb.Round18
