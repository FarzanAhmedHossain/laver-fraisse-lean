import LOEmb.Laver

/-!
# σ-condensation and rich suborders (report, Lemmas 20.1–20.4)

* `sigmaScattered_of_cover`, `sigmaScattered_of_subset_iUnion`: countable unions of
  σ-scattered pieces are σ-scattered.
* `sigmaScattered_of_monotone` (Lemma 20.1, fibre form): if `p : X → I` is monotone, `I` is
  σ-scattered and every fibre is σ-scattered, then `X` is σ-scattered. (Lemma 20.1 itself, for
  lexicographic sums, is `Laver.SigmaScattered.sigma`.)
* `goodSys_sigmaScattered`: σ-scattered sets form a `GoodSys`, so the generic condensation of
  `Laver/Order/Condense` applies; `SCl L` is the σ-condensation `L/≈` (Lemma 20.2).
* `sigmaScattered_class` (20.2(a)), `sigmaScattered_of_classes` (20.2(b)),
  `not_sigmaScattered_Ioo_classes` (20.2(c)), `nontrivial_classes`.
* `exists_dense_suborder` (Lemma 20.3).
* `betaC`, `alphaC`, `rich_of_suborder` (Lemma 20.4, in the form needed: richness and
  `ℵ₀ ≤ α, β`; regularity of `α, β` is not proved and not needed, see `rich_of_regular`).
-/

universe u

namespace LOEmb.Round14

open Laver LOEmb Cardinal Ordinal

section Cover

variable {X : Type u} [LinearOrder X]

theorem sigmaScattered_of_cover2 (T : ℕ × ℕ → Set X) (hT : ∀ x, ∃ i, x ∈ T i)
    (h : ∀ i, Scattered (T i)) : SigmaScattered X := by
  refine ⟨fun m => T m.unpair, ?_, fun m => h _⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨⟨n, k⟩, hx⟩ := hT x
  refine ⟨Nat.pair n k, ?_⟩
  rw [Nat.unpair_pair]
  exact hx

theorem sigmaScattered_of_cover (C : ℕ → Set X) (hC : ∀ x, ∃ n, x ∈ C n)
    (h : ∀ n, SigmaScattered (C n)) : SigmaScattered X := by
  choose S hS hSs using h
  refine sigmaScattered_of_cover2 (fun i => {x | ∃ hx : x ∈ C i.1,
    (⟨x, hx⟩ : C i.1) ∈ S i.1 i.2}) (fun x => ?_) (fun i => ?_)
  · obtain ⟨n, hn⟩ := hC x
    have : (⟨x, hn⟩ : C n) ∈ ⋃ k, S n k := (hS n) ▸ Set.mem_univ _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 this
    exact ⟨(n, k), hn, hk⟩
  · refine (hSs i.1 i.2).of_emb ?_
    exact Emb.ofStrictMono (fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (fun a b hab => hab)

/-- A subset of a subtype whose values lie in a σ-scattered set is σ-scattered. -/
theorem sigmaScattered_sub {L : Type u} [LinearOrder L] {T K : Set L} (A : Set T)
    (hA : ∀ z ∈ A, z.1 ∈ K) (hK : SigmaScattered K) : SigmaScattered A :=
  SigmaScattered.of_emb (Emb.ofStrictMono (fun z => (⟨z.1.1, hA z.1 z.2⟩ : K))
    (fun _ _ h => h)) hK

theorem sigmaScattered_of_subset_iUnion {L : Type u} [LinearOrder L] {T : Set L}
    (K : ℕ → Set L) (hT : T ⊆ ⋃ n, K n) (h : ∀ n, SigmaScattered (K n)) :
    SigmaScattered T := by
  refine sigmaScattered_of_cover (fun n => {z : T | z.1 ∈ K n}) (fun z => ?_)
    (fun n => sigmaScattered_sub _ (fun z hz => hz) (h n))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hT z.2)
  exact ⟨n, hn⟩

theorem sigmaScattered_union {L : Type u} [LinearOrder L] {K₁ K₂ : Set L}
    (h₁ : SigmaScattered K₁) (h₂ : SigmaScattered K₂) : SigmaScattered (K₁ ∪ K₂ : Set L) := by
  refine sigmaScattered_of_subset_iUnion (fun n => match n with | 0 => K₁ | _ + 1 => K₂) ?_ ?_
  · rintro z (hz | hz)
    · exact Set.mem_iUnion.2 ⟨0, hz⟩
    · exact Set.mem_iUnion.2 ⟨1, hz⟩
  · intro n
    rcases n with _ | n
    · exact h₁
    · exact h₂

/-- Lemma 20.1, fibre form. -/
theorem sigmaScattered_of_monotone {I : Type u} [LinearOrder I] (p : X → I) (hp : Monotone p)
    (hI : SigmaScattered I) (hF : ∀ i, SigmaScattered {x // p x = i}) : SigmaScattered X :=
  SigmaScattered.of_emb (Emb.ofIso (isoSigmaFiber p hp).symm) (SigmaScattered.sigma hI hF)

theorem sigmaScattered_of_finite' [Finite X] : SigmaScattered X :=
  Scattered.sigmaScattered scattered_of_finite

end Cover

section Good

variable {L : Type u} [LinearOrder L]

private theorem wsum_aux (W : Type u) [LinearOrder W] (hW : SigmaScattered W) (P : W → Set L)
    (hgood : ∀ w, SigmaScattered (P w))
    (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    SigmaScattered (⋃ w, P w : Set L) := by
  have hex : ∀ z : (⋃ w, P w : Set L), ∃ w, z.1 ∈ P w := fun z => Set.mem_iUnion.1 z.2
  choose p hp using hex
  refine sigmaScattered_of_monotone p ?_ hW (fun w => ?_)
  · intro a b hab
    by_contra h
    rw [not_le] at h
    exact absurd hab (not_le.2 (hlt _ _ h _ (hp b) _ (hp a)))
  · refine SigmaScattered.of_emb (Emb.ofStrictMono
      (fun z : {z // p z = w} => (⟨z.1.1, by have := hp z.1; rwa [z.2] at this⟩ : P w)) (fun _ _ h => h)) (hgood w)

/-- σ-scattered subsets form a good system (used for the σ-condensation `≈`). -/
theorem goodSys_sigmaScattered : GoodSys (fun K : Set L => SigmaScattered K) where
  empty := by
    have : Finite (∅ : Set L) := Set.finite_empty.to_subtype
    exact sigmaScattered_of_finite'
  single x := by
    have : Finite ({x} : Set L) := (Set.finite_singleton x).to_subtype
    exact sigmaScattered_of_finite'
  union K₁ K₂ h₁ h₂ _ := sigmaScattered_union h₁ h₂
  wsum W _ _ P _ hgood hlt :=
    wsum_aux W (Scattered.sigmaScattered scattered_of_wellFoundedLT) P hgood hlt
  rsum W _ _ P _ hgood hlt :=
    wsum_aux W (Scattered.sigmaScattered scattered_of_wellFoundedGT) P hgood hlt

variable (L) in
/-- The σ-condensation `L/≈` (report, Lemma 20.2): `x ≈ y` iff `[x, y]` is σ-scattered. -/
abbrev SCl : Type u := Classes (fun K : Set L => SigmaScattered K) goodSys_sigmaScattered

/-- The class map `L → L/≈`. -/
abbrev mkC (x : L) : SCl L := Quotient.mk _ x

theorem mkC_mono : Monotone (mkC : L → SCl L) := fun _ _ h =>
  (Classes.le_iff_out _).2 (Classes.out_mk_le_out_mk _ h)

/-- Lemma 20.2(a): each `≈`-class is σ-scattered. -/
theorem sigmaScattered_class (c : SCl L) : SigmaScattered (mkC ⁻¹' {c} : Set L) := by
  refine good_of_crel _ goodSys_sigmaScattered _
    (crel_classes_ordConnected _ goodSys_sigmaScattered c) (fun x hx y hy => ?_)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  exact (mk_eq_mk_iff _).1 (hx.trans hy.symm)

/-- Lemma 20.2(b): if `L/≈` is σ-scattered, so is `L`. -/
theorem sigmaScattered_of_classes (h : SigmaScattered (SCl L)) : SigmaScattered L :=
  sigmaScattered_of_monotone mkC mkC_mono h (fun c => SigmaScattered.of_emb
    (Emb.ofStrictMono (fun z : {x // mkC x = c} => (⟨z.1, z.2⟩ : (mkC ⁻¹' {c} : Set L)))
      (fun _ _ h => h)) (sigmaScattered_class c))

/-- If `L` is not σ-scattered, `L/≈` has at least two points. -/
theorem nontrivial_classes (hL : ¬ SigmaScattered L) : Nontrivial (SCl L) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have := good_univ_of_subsingleton _ goodSys_sigmaScattered h
  exact hL (SigmaScattered.of_emb (Emb.ofStrictMono (fun x => (⟨x, trivial⟩ : (Set.univ : Set L)))
    (fun _ _ h => h)) this)

/-- Lemma 20.2(c): open intervals of `L/≈` (equivalently, of a set of representatives) are not
σ-scattered. -/
theorem not_sigmaScattered_Ioo_classes {c d : SCl L} (hcd : c < d) :
    ¬ SigmaScattered (Set.Ioo c d) := by
  intro hIoo
  set a : L := Quotient.out c with ha
  set b : L := Quotient.out d with hb
  have hca : mkC a = c := Quotient.out_eq c
  have hdb : mkC b = d := Quotient.out_eq d
  have hab : a < b := (Classes.lt_iff_out _).1 hcd
  -- `[c, d]` is σ-scattered
  have hIcc : SigmaScattered (Set.Icc c d) := by
    refine sigmaScattered_of_subset_iUnion
      (fun n => match n with | 0 => Set.Ioo c d | 1 => {c} | _ + 2 => {d}) ?_ ?_
    · intro z hz
      rcases hz.1.eq_or_lt with h1 | h1
      · exact Set.mem_iUnion.2 ⟨1, show z ∈ ({c} : Set (SCl L)) from h1.symm⟩
      rcases hz.2.eq_or_lt with h2 | h2
      · exact Set.mem_iUnion.2 ⟨2, show z ∈ ({d} : Set (SCl L)) from h2⟩
      · exact Set.mem_iUnion.2 ⟨0, show z ∈ Set.Ioo c d from ⟨h1, h2⟩⟩
    · have hs : ∀ e : SCl L, SigmaScattered ({e} : Set (SCl L)) := fun e => by
        have : Finite ({e} : Set (SCl L)) := (Set.finite_singleton e).to_subtype
        exact sigmaScattered_of_finite'
      intro n
      rcases n with _ | _ | n
      · exact hIoo
      · exact hs c
      · exact hs d
  -- hence `[a, b]` is σ-scattered
  have hab' : SigmaScattered (Set.Icc a b) := by
    let p : Set.Icc a b → Set.Icc c d := fun z =>
      ⟨mkC z.1, hca ▸ mkC_mono z.2.1, hdb ▸ mkC_mono z.2.2⟩
    refine sigmaScattered_of_monotone p (fun z w h => mkC_mono h) hIcc (fun e => ?_)
    refine SigmaScattered.of_emb (Emb.ofStrictMono
      (fun z : {z // p z = e} => (⟨z.1.1, congrArg Subtype.val z.2⟩ : (mkC ⁻¹' {e.1} : Set L)))
      (fun _ _ h => h)) (sigmaScattered_class e.1)
  have hcrel : CRel (fun K : Set L => SigmaScattered K) a b := by
    intro K hK _
    rw [Set.uIcc_of_le hab.le] at hK
    exact SigmaScattered.of_emb (Emb.ofStrictMono (fun z : K => (⟨z.1, hK z.2⟩ : Set.Icc a b))
      (fun _ _ h => h)) hab'
  have : mkC a = mkC b := (mk_eq_mk_iff _).2 hcrel
  rw [hca, hdb] at this
  exact hcd.ne this

end Good

section Rich

/-- Lemma 20.3. If `y` is not σ-scattered and every non-σ-scattered order embeddable in `y`
is above `y`, then `y` has a nontrivial dense suborder `E ≡ y` all of whose open intervals are
above `y`. -/
theorem exists_dense_suborder (y : Type u) [LinearOrder y] (hy : ¬ SigmaScattered y)
    (hmin : ∀ (Z : Type u) [LinearOrder Z], Emb Z y → ¬ SigmaScattered Z → Emb y Z) :
    ∃ (E : Type u) (_ : LinearOrder E), Nontrivial E ∧ DenselyOrdered E ∧ Emb E y ∧ Emb y E ∧
      ∀ a b : E, a < b → Emb y (Set.Ioo a b) := by
  refine ⟨SCl y, inferInstance, nontrivial_classes hy, inferInstance,
    emb_classes _ goodSys_sigmaScattered,
    hmin _ (emb_classes _ goodSys_sigmaScattered) (fun h => hy (sigmaScattered_of_classes h)),
    fun a b hab => hmin _ ?_ (not_sigmaScattered_Ioo_classes hab)⟩
  exact (Emb.ofStrictMono (fun z : Set.Ioo a b => z.1) (fun _ _ h => h)).trans
    (emb_classes _ goodSys_sigmaScattered)

/-- The least cardinal `β` such that the initial ordinal `β.ord` does not embed in `y`. -/
noncomputable def betaC (y : Type u) [LinearOrder y] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ¬ Emb κ.ord.ToType y}

/-- The least cardinal `α` such that `(α.ord)*` does not embed in `y`. -/
noncomputable def alphaC (y : Type u) [LinearOrder y] : Cardinal.{u} := betaC yᵒᵈ

variable {y : Type u} [LinearOrder y]

theorem not_emb_betaC : ¬ Emb (betaC y).ord.ToType y := by
  have hne : {κ : Cardinal.{u} | ¬ Emb κ.ord.ToType y}.Nonempty :=
    ⟨Order.succ #y, (not_emb_ord_of_mk_lt y (Order.lt_succ _)).1⟩
  exact csInf_mem hne

theorem emb_of_lt_betaC {κ : Cardinal.{u}} (h : κ < betaC y) : Emb κ.ord.ToType y := by
  by_contra h'
  exact not_lt.2 (csInf_le (OrderBot.bddBelow _) h') h

theorem not_emb_alphaC : ¬ Emb ((alphaC y).ord.ToType)ᵒᵈ y := fun h =>
  not_emb_betaC (y := yᵒᵈ) (emb_dual_left.1 h)

theorem emb_of_lt_alphaC {κ : Cardinal.{u}} (h : κ < alphaC y) : Emb (κ.ord.ToType)ᵒᵈ y :=
  emb_dual_left.2 (emb_of_lt_betaC (y := yᵒᵈ) h)

theorem aleph0_le_betaC (hq : Emb ℚ y) : ℵ₀ ≤ betaC y := by
  by_contra h
  rw [not_le] at h
  apply not_emb_betaC (y := y)
  have hN : #(ULift.{u} ℕ) = ℵ₀ := by simp
  have h1 : (betaC y).ord ≤ typeLT (ULift.{u} ℕ) :=
    (Cardinal.ord_le_ord.2 (hN ▸ h.le)).trans (ord_le_type _)
  have h2 : Emb (betaC y).ord.ToType (ULift.{u} ℕ) := (emb_iff_le_typeLT _).2 h1
  refine h2.trans (Emb.trans ?_ hq)
  exact Emb.ofStrictMono (fun n => ((n.down : ℕ) : ℚ)) (fun a b h => by
    simpa using (show a.down < b.down from h))

theorem aleph0_le_alphaC (hq : Emb ℚ y) : ℵ₀ ≤ alphaC y :=
  aleph0_le_betaC (y := yᵒᵈ) (emb_rat_dual_iff.2 hq)

/-- Lemma 20.4 (in the form used): a nontrivial dense order all of whose open intervals are
above `y` is `Rich (alphaC y) (betaC y)`. -/
theorem rich_of_suborder (hq : Emb ℚ y) {E : Type u} [LinearOrder E] [DenselyOrdered E]
    (hE : ∀ a b : E, a < b → Emb y (Set.Ioo a b)) : Rich (alphaC y) (betaC y) E :=
  rich_of_regular (aleph0_le_alphaC hq) (aleph0_le_betaC hq) fun a b hab =>
    ⟨fun _ _ hκ => (emb_of_lt_alphaC hκ).trans (hE a b hab),
     fun _ _ hκ => (emb_of_lt_betaC hκ).trans (hE a b hab)⟩

end Rich

end LOEmb.Round14
