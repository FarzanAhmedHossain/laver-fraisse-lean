import LOEmb.Basic

/-!
# Round 19: the order-theoretic core of report §24.4 (24.32–24.36, 24.38 gluing)

Everything here is abstract: `A` is a linear order with the strong-rigidity
property `SR A κ` at an infinite cardinal `κ` (in the report: `A ∈ 𝓡^{SR}_𝔠`,
`κ = 𝔠`), positions live in an arbitrary linear order `P` (in the report
`Π_A ≅ [-∞,∞]`), and "countable" blocks are replaced by "blocks of size `< κ`"
wherever smallness is used.  No real analysis is used.
-/

open Cardinal Set LOEmb

universe u v w

namespace R19

/-! ## Cardinal helpers -/

section CardHelpers

variable {α : Type u}

theorem large_diff {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {S E : Set α} (hS : κ ≤ #S)
    (hE : #E < κ) : κ ≤ #(S \ E : Set α) := by
  by_contra h
  push Not at h
  have h1 : #S ≤ #(S \ E : Set α) + #E := by
    calc #S ≤ #((S \ E) ∪ E : Set α) := mk_le_mk_of_subset (by intro x hx; by_cases hxE : x ∈ E
                                                                <;> simp [hx, hxE])
      _ ≤ _ := mk_union_le _ _
  exact absurd (lt_of_le_of_lt (hS.trans h1) (add_lt_of_lt hκ h hE)) (lt_irrefl _)

theorem nonempty_of_large {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {S : Set α} (hS : κ ≤ #S) :
    S.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  simp at hS
  exact absurd (hS ▸ hκ) (by simp)

theorem small_union {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {S E : Set α} (hS : #S < κ)
    (hE : #E < κ) : #(S ∪ E : Set α) < κ :=
  lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hκ hS hE)

theorem small_empty {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : #(∅ : Set α) < κ := by
  simpa using lt_of_lt_of_le aleph0_pos hκ

theorem small_image {β : Type u} {κ : Cardinal.{u}} (f : α → β) {S : Set α} (hS : #S < κ) :
    #(f '' S) < κ :=
  lt_of_le_of_lt mk_image_le hS

end CardHelpers

/-! ## Strong rigidity -/

/-- **Strong rigidity at `κ`** (report §24.4, `(SR)` together with the interval-size
condition), in the parametric form: for every linear order `U` and strictly
increasing `ι, h : U → A`, the maps `h` and `ι` differ at fewer than `κ` points.
(For `U ⊆ A` and `ι` the inclusion this is the report's `(SR)`; `SR.ofSet` shows the
set form implies the parametric form.) -/
structure SR (A : Type u) [LinearOrder A] (κ : Cardinal.{u}) : Prop where
  aleph0_le : ℵ₀ ≤ κ
  large : ∀ a b : A, a < b → κ ≤ #(Ioo a b)
  moves : ∀ (U : Type u) [LinearOrder U] (ι h : U → A), StrictMono ι → StrictMono h →
    #{x : U | h x ≠ ι x} < κ

variable {A : Type u} [LinearOrder A] {κ : Cardinal.{u}}

/-- The set form of `(SR)` implies the parametric form. -/
theorem SR.ofSet (hκ : ℵ₀ ≤ κ) (hlarge : ∀ a b : A, a < b → κ ≤ #(Ioo a b))
    (hset : ∀ (U : Set A) (h : U → A), StrictMono h → #{u : U | h u ≠ (u : A)} < κ) :
    SR A κ := by
  refine ⟨hκ, hlarge, ?_⟩
  intro U _ ι h hι hh
  let E : U ≃ range ι := Equiv.ofInjective ι hι.injective
  let h' : range ι → A := fun r => h (E.symm r)
  have hEmono : StrictMono (E.symm) := by
    intro r s hrs
    have hr : ι (E.symm r) = r := by
      have := E.apply_symm_apply r; exact congrArg Subtype.val this
    have hs : ι (E.symm s) = s := by
      have := E.apply_symm_apply s; exact congrArg Subtype.val this
    have : ι (E.symm r) < ι (E.symm s) := by rw [hr, hs]; exact hrs
    exact hι.lt_iff_lt.1 this
  have hh' : StrictMono h' := hh.comp hEmono
  have key := hset (range ι) h' hh'
  refine lt_of_le_of_lt ?_ key
  refine mk_le_of_injective (f := fun x : {x : U | h x ≠ ι x} =>
    (⟨E x.1, ?_⟩ : {u : range ι | h' u ≠ (u : A)})) ?_
  · show h (E.symm (E x.1)) ≠ ((E x.1 : range ι) : A)
    rw [E.symm_apply_apply]
    exact x.2
  · intro x y hxy
    simp only [Subtype.mk.injEq] at hxy
    exact Subtype.ext (E.injective hxy)

/-- **24.32(b), parametric co-small rigidity.** If `ι, h : U → A` are strictly increasing
and the range of `ι` is co-small, then `h = ι`. -/
theorem SR.rigid (hA : SR A κ) {U : Type u} [LinearOrder U] {ι h : U → A}
    (hι : StrictMono ι) (hh : StrictMono h) (hU : #((range ι)ᶜ : Set A) < κ) : h = ι := by
  funext x
  by_contra hx
  set M : Set U := {x : U | h x ≠ ι x}
  have hM : #M < κ := hA.moves U ι h hι hh
  have hMi : #(ι '' M) < κ := small_image ι hM
  set E : Set A := (range ι)ᶜ ∪ ι '' M
  have hE : #E < κ := small_union hA.aleph0_le hU hMi
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · -- `h x < ι x`
    obtain ⟨a, ⟨ha1, ha2⟩, haE⟩ :=
      nonempty_of_large hA.aleph0_le (large_diff hA.aleph0_le (hA.large _ _ hlt) hE)
    have har : a ∈ range ι := by
      by_contra hn; exact haE (Or.inl hn)
    obtain ⟨y, rfl⟩ := har
    have hy : h y = ι y := by
      by_contra hn; exact haE (Or.inr ⟨y, hn, rfl⟩)
    have hyx : y < x := hι.lt_iff_lt.1 ha2
    have := hh hyx
    rw [hy] at this
    exact absurd ha1 (not_lt.2 this.le)
  · obtain ⟨a, ⟨ha1, ha2⟩, haE⟩ :=
      nonempty_of_large hA.aleph0_le (large_diff hA.aleph0_le (hA.large _ _ hlt) hE)
    have har : a ∈ range ι := by
      by_contra hn; exact haE (Or.inl hn)
    obtain ⟨y, rfl⟩ := har
    have hy : h y = ι y := by
      by_contra hn; exact haE (Or.inr ⟨y, hn, rfl⟩)
    have hyx : x < y := hι.lt_iff_lt.1 ha1
    have := hh hyx
    rw [hy] at this
    exact absurd ha2 (not_lt.2 this.le)

/-- **24.32(b) (set form).** If `|A ∖ U| < κ`, every strictly increasing `h : U → A` is
the inclusion. -/
theorem SR.cosmall_rigid (hA : SR A κ) {U : Set A} (hU : #(Uᶜ : Set A) < κ) {h : U → A}
    (hh : StrictMono h) (u : U) : h u = u := by
  have := hA.rigid (ι := Subtype.val) (h := h) (Subtype.val_strictMono _) hh
    (by rwa [Subtype.range_coe])
  exact congrFun this u

/-- **(R)**: removing finitely many points, the only embedding into `A` is the inclusion. -/
theorem SR.finite_rigid (hA : SR A κ) {F : Set A} (hF : F.Finite) {h : (Fᶜ : Set A) → A}
    (hh : StrictMono h) (u : (Fᶜ : Set A)) : h u = u :=
  hA.cosmall_rigid (by rw [compl_compl]; exact lt_of_lt_of_le hF.lt_aleph0 hA.aleph0_le) hh u

/-- **(R)**, embedding form: every order embedding `A ↪o A` is the identity. -/
theorem SR.selfEmb_eq_id (hA : SR A κ) (f : A ↪o A) (a : A) : f a = a := by
  have := hA.rigid (ι := id) (h := f) strictMono_id f.strictMono (by simpa using lt_of_lt_of_le aleph0_pos hA.aleph0_le)
  exact congrFun this a

/-- **Co-small subsets inherit `SR`** (base step of 24.41). -/
theorem SR.restrict (hA : SR A κ) {S : Set A} (hS : #(Sᶜ : Set A) < κ) : SR S κ := by
  refine ⟨hA.aleph0_le, ?_, ?_⟩
  · intro a b hab
    have h1 := large_diff hA.aleph0_le (hA.large _ _ hab) hS
    refine h1.trans (mk_le_of_injective (f := fun x : (Ioo (a : A) b \ Sᶜ : Set A) =>
      (⟨⟨x.1, by simpa using x.2.2⟩, x.2.1⟩ : Ioo a b)) ?_)
    intro x y hxy
    simp only [Subtype.mk.injEq] at hxy
    exact Subtype.ext hxy
  · intro U _ ι h hι hh
    have := hA.moves U (fun x => (ι x : A)) (fun x => (h x : A))
      ((Subtype.val_strictMono _).comp hι) ((Subtype.val_strictMono _).comp hh)
    refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) this
    intro x hx hx'
    exact hx (Subtype.ext hx')

/-! ## Positions and block systems -/

section Blocks

variable {P : Type v} [LinearOrder P]

/-- Positions are dense in the sense needed in §24.4: every nonempty open interval of
positions contains the positions of a nondegenerate interval of `A`.  (For
`Π_A ≅ [-∞,∞]` and `A ⊆ ℝ` dense this is `posDense_of_between`.) -/
def PosDense (pos : A → P) : Prop :=
  ∀ p q : P, p < q → ∃ b b' : A, b < b' ∧ ∀ a, b < a → a < b' → p < pos a ∧ pos a < q

/-- If between any two positions there is the position of a point of `A`, positions are
dense in the sense of `PosDense`. -/
theorem posDense_of_between {pos : A → P} (hpos : StrictMono pos)
    (h : ∀ p q : P, p < q → ∃ a, p < pos a ∧ pos a < q) : PosDense pos := by
  intro p q hpq
  obtain ⟨a1, h1, h1'⟩ := h p q hpq
  obtain ⟨a2, h2, h2'⟩ := h (pos a1) q h1'
  refine ⟨a1, a2, hpos.lt_iff_lt.1 h2, fun a ha1 ha2 => ⟨h1.trans (hpos ha1), (hpos ha2).trans h2'⟩⟩

/-- **Block systems** (report §24.4, Definition), abstractly: a linear order `X` with a
monotone projection `π : X → A` (the blocks are the fibres), and an interval
`(lo, hi)` of positions with
* (B1) every point of `X` projects to a position in `[lo, hi]`;
* (B2) fewer than `κ` positions in `(lo, hi)` carry empty blocks.
(For `X = Σ_a L_a` see `BlockSys.ofSigma`.) -/
structure BlockSys (A : Type u) [LinearOrder A] (P : Type v) [LinearOrder P] (pos : A → P)
    (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] where
  π : X → A
  mono : Monotone π
  lo : P
  hi : P
  B1 : ∀ x, lo ≤ pos (π x) ∧ pos (π x) ≤ hi
  B2 : #{a : A | pos a ∈ Ioo lo hi ∧ ∀ x, π x ≠ a} < κ

variable {pos : A → P} {X : Type u} [LinearOrder X]

namespace BlockSys

theorem lt_of_π_lt (B : BlockSys A P pos κ X) {x y : X} (h : B.π x < B.π y) : x < y := by
  by_contra hn
  exact absurd (B.mono (not_lt.1 hn)) (not_le.2 h)

/-- Many nonempty blocks in every open interval of positions inside `[lo, hi]`, even
after removing a small set `E`. -/
theorem large_of_pos (B : BlockSys A P pos κ X) (hA : SR A κ) (hd : PosDense pos)
    {p q : P} (hpq : p < q) (hp : B.lo ≤ p) (hq : q ≤ B.hi) {E : Set A} (hE : #E < κ) :
    κ ≤ #{a : A | p < pos a ∧ pos a < q ∧ (∃ x, B.π x = a) ∧ a ∉ E} := by
  obtain ⟨b, b', hbb, hpos⟩ := hd p q hpq
  have h1 := large_diff hA.aleph0_le (hA.large _ _ hbb) (small_union hA.aleph0_le B.B2 hE)
  refine h1.trans (mk_le_mk_of_subset ?_)
  rintro a ⟨⟨ha1, ha2⟩, haE⟩
  obtain ⟨hpa, hqa⟩ := hpos a ha1 ha2
  refine ⟨hpa, hqa, ?_, fun h => haE (Or.inr h)⟩
  by_contra hn
  push Not at hn
  exact haE (Or.inl ⟨⟨hp.trans_lt hpa, hqa.trans_le hq⟩, hn⟩)

/-- Many nonempty blocks strictly between any two blocks of `X`. -/
theorem large_between (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {x x' : X} (hxx : B.π x < B.π x') {E : Set A} (hE : #E < κ) :
    κ ≤ #{a : A | a ∈ Ioo (B.π x) (B.π x') ∧ (∃ y, B.π y = a) ∧ a ∉ E} := by
  refine (B.large_of_pos hA hd (hpos hxx) (B.B1 x).1 (B.B1 x').2 hE).trans
    (mk_le_mk_of_subset ?_)
  rintro a ⟨h1, h2, h3, h4⟩
  exact ⟨⟨hpos.lt_iff_lt.1 h1, hpos.lt_iff_lt.1 h2⟩, h3, h4⟩

/-- **Core of 24.32(c).** If all points of the nonempty blocks strictly between the blocks
of `x` and `x'` (except blocks in a small set `F`) are mapped by `e` into a small set
`W`, we have a contradiction. -/
theorem core_sep (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {T : Type u} (e : X → T) (he : Function.Injective e)
    {x x' : X} (hxx : B.π x < B.π x') {F : Set A} (hF : #F < κ) {W : Set T}
    (hW : #W < κ) (hmem : ∀ y, x < y → y < x' → B.π y ∉ F → e y ∈ W) : False := by
  set D := {a : A | a ∈ Ioo (B.π x) (B.π x') ∧ (∃ y, B.π y = a) ∧ a ∉ F}
  have hD : κ ≤ #D := B.large_between hA hpos hd hxx hF
  have hDW : #D ≤ #W := by
    refine mk_le_of_injective (f := fun a : D =>
      (⟨e (Classical.choose a.2.2.1), ?_⟩ : W)) ?_
    · have hc := Classical.choose_spec a.2.2.1
      refine hmem _ (B.lt_of_π_lt ?_) (B.lt_of_π_lt ?_) ?_
      · rw [hc]; exact a.2.1.1
      · rw [hc]; exact a.2.1.2
      · rw [hc]; exact a.2.2.2
    · intro a b hab
      simp only [Subtype.mk.injEq] at hab
      have := he hab
      have ha := Classical.choose_spec a.2.2.1
      have hb := Classical.choose_spec b.2.2.1
      apply Subtype.ext
      rw [← ha, ← hb, this]
  exact absurd (hD.trans hDW) (not_le.2 hW)

/-- **24.32(c) (block map), convex form.** Two points of `X` in different blocks are not
mapped by an embedding into the same convex subset of size `< κ` of the target. -/
theorem block_sep_convex (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {T : Type u} [LinearOrder T] (e : X ↪o T) {C : Set T}
    (hC : C.OrdConnected) (hCs : #C < κ) {x x' : X} (hxx : B.π x < B.π x')
    (hx : e x ∈ C) (hx' : e x' ∈ C) : False :=
  B.core_sep hA hpos hd e e.injective hxx (F := ∅) (small_empty hA.aleph0_le) hCs
    (fun _ h1 h2 _ => hC.out hx hx' ⟨(e.lt_iff_lt.2 h1).le, (e.lt_iff_lt.2 h2).le⟩)

/-- **24.32(c) (block map), projection form.** Let `ρ : T → A` be monotone on a set `Z`
with fibres (inside `Z`) of size `< κ`, and suppose every block outside a small set `F`
is mapped into `Z`.  Then points of `X` in different blocks, mapped into `Z`, have
different `ρ`-values. -/
theorem block_sep (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {T : Type u} [LinearOrder T] (e : X ↪o T) (Z : Set T) (ρ : T → A)
    (hρ : ∀ t ∈ Z, ∀ t' ∈ Z, t ≤ t' → ρ t ≤ ρ t')
    (hfib : ∀ c, #{t | t ∈ Z ∧ ρ t = c} < κ) {F : Set A} (hF : #F < κ)
    (hFZ : ∀ y, B.π y ∉ F → e y ∈ Z) {x x' : X} (hxx : B.π x < B.π x')
    (hx : e x ∈ Z) (hx' : e x' ∈ Z) : ρ (e x) ≠ ρ (e x') := by
  intro hρeq
  refine B.core_sep hA hpos hd e e.injective hxx hF (hfib (ρ (e x))) ?_
  intro y h1 h2 hyF
  have hyZ := hFZ y hyF
  refine ⟨hyZ, le_antisymm ?_ ?_⟩
  · rw [hρeq]; exact hρ _ hyZ _ hx' (e.lt_iff_lt.2 h2).le
  · exact hρ _ hx _ hyZ (e.lt_iff_lt.2 h1).le

/-- A section of the projection over its range, through a prescribed point. -/
noncomputable def sect (B : BlockSys A P pos κ X) (x0 : X) (s : range B.π) : X :=
  if (s : A) = B.π x0 then x0 else Classical.choose s.2

theorem π_sect (B : BlockSys A P pos κ X) (x0 : X) (s : range B.π) :
    B.π (B.sect x0 s) = s := by
  unfold sect
  split_ifs with h
  · exact h.symm
  · exact Classical.choose_spec s.2

theorem sect_self (B : BlockSys A P pos κ X) (x0 : X) :
    B.sect x0 ⟨B.π x0, mem_range_self x0⟩ = x0 := by
  simp [sect]

theorem sect_strictMono (B : BlockSys A P pos κ X) (x0 : X) : StrictMono (B.sect x0) := by
  intro s s' h
  apply B.lt_of_π_lt
  rw [π_sect, π_sect]; exact h

/-- **24.33(a) (block identity).** Let `X` be a block system whose interval contains all
positions, and `X'` an order with a monotone projection `π'` to `A` whose fibres have size
`< κ`.  Then every embedding `e : X ↪o X'` maps each block of `X` into the block of `X'`
with the same index. -/
theorem block_identity (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) (hfull : ∀ a, pos a ∈ Ioo B.lo B.hi) {X' : Type u} [LinearOrder X']
    (π' : X' → A) (hπ' : Monotone π') (hfib : ∀ c, #{y | π' y = c} < κ) (e : X ↪o X')
    (x : X) : π' (e x) = B.π x := by
  let h : range B.π → A := fun s => π' (e (B.sect x s))
  have hh : StrictMono h := by
    intro s s' hss
    have hlt : B.sect x s < B.sect x s' := B.sect_strictMono x hss
    refine lt_of_le_of_ne (hπ' (e.lt_iff_lt.2 hlt).le) ?_
    have hπlt : B.π (B.sect x s) < B.π (B.sect x s') := by
      rw [π_sect, π_sect]; exact hss
    exact B.block_sep hA hpos hd e univ π' (fun t _ t' _ htt => hπ' htt)
      (fun c => by simpa using hfib c) (F := ∅)
      (small_empty hA.aleph0_le)
      (fun _ _ => trivial) hπlt trivial trivial
  have hcompl : #((range B.π)ᶜ : Set A) < κ := by
    refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) B.B2
    intro a ha
    exact ⟨hfull a, fun y hy => ha ⟨y, hy⟩⟩
  have h2 := hA.cosmall_rigid hcompl hh ⟨B.π x, mem_range_self x⟩
  simp only [h] at h2
  rwa [sect_self] at h2

/-- **Spacers meet at most one block** (first step of 24.34).  If `C` is a convex
scattered subset of the target, all points of `X` mapped into `C` lie in one block. -/
theorem spacer_one_block (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {T : Type u} [LinearOrder T] (e : X ↪o T) {C : Set T}
    (hC : C.OrdConnected) (hCs : Scattered C) {x x' : X} (hx : e x ∈ C) (hx' : e x' ∈ C) :
    B.π x = B.π x' := by
  -- reduce to `π x < π x'`
  suffices key : ∀ x x' : X, e x ∈ C → e x' ∈ C → ¬ B.π x < B.π x' by
    rcases lt_trichotomy (B.π x) (B.π x') with h | h | h
    · exact absurd h (key x x' hx hx')
    · exact h
    · exact absurd h (key x' x hx' hx)
  intro x x' hx hx' hxx
  let G : Set A := {a : A | a ∈ Ioo (B.π x) (B.π x') ∧ ∃ y, B.π y = a}
  have hlarge : ∀ y y' : X, B.π y < B.π y' → κ ≤ #{a : A | a ∈ Ioo (B.π y) (B.π y') ∧
      (∃ z, B.π z = a) ∧ a ∉ (∅ : Set A)} :=
    fun y y' h => B.large_between hA hpos hd h (small_empty hA.aleph0_le)
  have : DenselyOrdered G := by
    constructor
    intro a b hab
    have ha := Classical.choose_spec a.2.2
    have hb := Classical.choose_spec b.2.2
    have hlt : B.π (Classical.choose a.2.2) < B.π (Classical.choose b.2.2) := by
      rw [ha, hb]; exact hab
    obtain ⟨c, ⟨hc1, hc2⟩, hc3, -⟩ := nonempty_of_large hA.aleph0_le (hlarge _ _ hlt)
    rw [ha] at hc1; rw [hb] at hc2
    exact ⟨⟨c, ⟨a.2.1.1.trans hc1, hc2.trans b.2.1.2⟩, hc3⟩, hc1, hc2⟩
  have : Nontrivial G := by
    rw [← Cardinal.one_lt_iff_nontrivial]
    refine lt_of_lt_of_le (lt_of_lt_of_le one_lt_aleph0 hA.aleph0_le)
      ((hlarge x x' hxx).trans (mk_le_mk_of_subset ?_))
    rintro a ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  obtain ⟨q⟩ := Order.embedding_from_countable_to_dense (α := ℚ) (β := G)
  let f : G → C := fun a => ⟨e (Classical.choose a.2.2), by
    have ha := Classical.choose_spec a.2.2
    refine hC.out hx hx' ⟨(e.lt_iff_lt.2 (B.lt_of_π_lt ?_)).le,
      (e.lt_iff_lt.2 (B.lt_of_π_lt ?_)).le⟩
    · rw [ha]; exact a.2.1.1
    · rw [ha]; exact a.2.1.2⟩
  have hf : StrictMono f := by
    intro a b hab
    have ha := Classical.choose_spec a.2.2
    have hb := Classical.choose_spec b.2.2
    show e (Classical.choose a.2.2) < e (Classical.choose b.2.2)
    refine e.lt_iff_lt.2 (B.lt_of_π_lt ?_)
    rw [ha, hb]; exact hab
  exact hCs ⟨q.trans (OrderEmbedding.ofStrictMono f hf)⟩

/-- **Lemma 24.34 (generalized separation, GS).** Let `X` be a block system and
`r₁ < r₂` positions in `[lo, hi]`.  Let `T` be a linear order with `n` convex scattered
"spacers" `S i`; on the rest `Z = T ∖ ⋃ S i` let `ρ : T → A` be monotone with fibres of
size `< κ` (the blocks `M^i_a` of the `Z_i`, increasing supports), and suppose no point of
`Z` has its `ρ`-position in `(r₁, r₂)`.  Then `X` does not embed in `T`. -/
theorem GS (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) {r₁ r₂ : P} (hr : r₁ < r₂) (hr₁ : B.lo ≤ r₁) (hr₂ : r₂ ≤ B.hi)
    {T : Type u} [LinearOrder T] {n : ℕ} (S : Fin n → Set T)
    (hSc : ∀ i, (S i).OrdConnected) (hSs : ∀ i, Scattered (S i)) (ρ : T → A)
    (hρ : ∀ t ∈ (⋃ i, S i)ᶜ, ∀ t' ∈ (⋃ i, S i)ᶜ, t ≤ t' → ρ t ≤ ρ t')
    (hfib : ∀ c, #{t | t ∈ (⋃ i, S i)ᶜ ∧ ρ t = c} < κ)
    (hgap : ∀ t ∈ (⋃ i, S i)ᶜ, pos (ρ t) ∉ Ioo r₁ r₂) : IsEmpty (X ↪o T) := by
  constructor
  intro e
  set Z : Set T := (⋃ i, S i)ᶜ
  -- the blocks meeting the spacers
  let Fi : Fin n → Set A := fun i => {a | ∃ y, B.π y = a ∧ e y ∈ S i}
  have hFi : ∀ i, (Fi i).Subsingleton := by
    rintro i a ⟨y, rfl, hy⟩ b ⟨y', rfl, hy'⟩
    exact B.spacer_one_block hA hpos hd e (hSc i) (hSs i) hy hy'
  set F : Set A := ⋃ i, Fi i
  have hFfin : F.Finite := Set.finite_iUnion fun i => (hFi i).finite
  have hF : #F < κ := lt_of_lt_of_le hFfin.lt_aleph0 hA.aleph0_le
  have hFZ : ∀ y, B.π y ∉ F → e y ∈ Z := by
    intro y hy hyS
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hyS
    exact hy (Set.mem_iUnion.2 ⟨i, y, rfl, hi⟩)
  -- the block map on the positions in `(r₁, r₂)`
  set U : Set A := {a : A | r₁ < pos a ∧ pos a < r₂ ∧ (∃ x, B.π x = a) ∧ a ∉ F}
  have hU : κ ≤ #U := B.large_of_pos hA hd hr hr₁ hr₂ hF
  let σ : U → X := fun a => Classical.choose a.2.2.2.1
  have hσ : ∀ a : U, B.π (σ a) = a := fun a => Classical.choose_spec a.2.2.2.1
  have hσZ : ∀ a : U, e (σ a) ∈ Z := fun a => hFZ _ (by rw [hσ]; exact a.2.2.2.2)
  let h : U → A := fun a => ρ (e (σ a))
  have hh : StrictMono h := by
    intro a b hab
    have hlt : B.π (σ a) < B.π (σ b) := by rw [hσ, hσ]; exact hab
    refine lt_of_le_of_ne (hρ _ (hσZ a) _ (hσZ b) (e.lt_iff_lt.2 (B.lt_of_π_lt hlt)).le) ?_
    exact B.block_sep hA hpos hd e Z ρ hρ hfib hF hFZ hlt (hσZ a) (hσZ b)
  have hM := hA.moves U Subtype.val h (Subtype.val_strictMono _) hh
  obtain ⟨a, haU, haM⟩ := nonempty_of_large hA.aleph0_le
    (large_diff hA.aleph0_le hU (small_image Subtype.val hM))
  have hfix : h ⟨a, haU⟩ = a := by
    by_contra hn
    exact haM ⟨⟨a, haU⟩, hn, rfl⟩
  have := hgap _ (hσZ ⟨a, haU⟩)
  exact this (by
    show pos (h ⟨a, haU⟩) ∈ Ioo r₁ r₂
    rw [hfix]; exact ⟨haU.1, haU.2.1⟩)

/-- The lexicographic sum `Σ_a L_a` as a block system (the report's identification
`X = Σ_a L_a`), under (B1) and (B2) stated on the blocks. -/
def ofSigma (L : A → Type u) [∀ a, LinearOrder (L a)] (lo hi : P)
    (hB1 : ∀ a, Nonempty (L a) → lo ≤ pos a ∧ pos a ≤ hi)
    (hB2 : #{a : A | pos a ∈ Ioo lo hi ∧ IsEmpty (L a)} < κ) :
    BlockSys A P pos κ (Σₗ a, L a) where
  π x := (ofLex x).1
  mono := by
    intro x y hxy
    rcases hxy.lt_or_eq with h | rfl
    · revert h
      rcases x with ⟨i, a⟩
      rcases y with ⟨i', a'⟩
      rintro (⟨_, _, h⟩ | ⟨_, _, _⟩)
      · exact h.le
      · exact le_rfl
    · exact le_rfl
  lo := lo
  hi := hi
  B1 x := hB1 _ ⟨(ofLex x).2⟩
  B2 := by
    refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) hB2
    rintro a ⟨ha, hne⟩
    refine ⟨ha, ⟨fun l => hne (toLex ⟨a, l⟩) rfl⟩⟩

/-- **24.33(b), generalized (block position).**  Let `X` be a block system whose interval
contains all positions, and let the target `T` consist of a convex scattered set `Wsp`
(the `ω₁`-block of `A[p:ω₁]`, or any spacer) and a rest on which `ρ : T → A` is strictly
increasing (the `A`-part).  Then for every embedding `e : X ↪o T`, every `y ∈ X` and every
`t ∉ Wsp`: `ρ t < π y → t < e y` and `π y < ρ t → e y < t`.  (The image of a block lies
"at its own position".) -/
theorem block_position (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) (hfull : ∀ a, pos a ∈ Ioo B.lo B.hi) {T : Type u} [LinearOrder T]
    (e : X ↪o T) {Wsp : Set T} (hWc : Wsp.OrdConnected) (hWs : Scattered Wsp) (ρ : T → A)
    (hρ : ∀ t ∈ Wspᶜ, ∀ t' ∈ Wspᶜ, t < t' → ρ t < ρ t') (y : X) (t : T) (ht : t ∉ Wsp) :
    (ρ t < B.π y → t < e y) ∧ (B.π y < ρ t → e y < t) := by
  -- blocks meeting the spacer: at most one
  set F : Set A := {a | ∃ z, B.π z = a ∧ e z ∈ Wsp}
  have hFs : F.Subsingleton := by
    rintro a ⟨z, rfl, hz⟩ b ⟨z', rfl, hz'⟩
    exact B.spacer_one_block hA hpos hd e hWc hWs hz hz'
  have hF : #F < κ := lt_of_lt_of_le hFs.finite.lt_aleph0 hA.aleph0_le
  have hFZ : ∀ z, B.π z ∉ F → e z ∉ Wsp := fun z hz hzW => hz ⟨z, rfl, hzW⟩
  have hρm : ∀ t ∈ Wspᶜ, ∀ t' ∈ Wspᶜ, t ≤ t' → ρ t ≤ ρ t' := by
    intro t ht t' ht' h
    rcases h.lt_or_eq with h | rfl
    · exact (hρ t ht t' ht' h).le
    · exact le_rfl
  have hE : #{a : A | ∀ x, B.π x ≠ a} < κ := by
    refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) B.B2
    intro a ha; exact ⟨hfull a, ha⟩
  -- the block map is the identity off `F`
  have hid : ∀ z, B.π z ∉ F → ρ (e z) = B.π z := by
    intro z hz
    set U : Set A := range B.π \ F
    let h : U → A := fun a => ρ (e (B.sect z ⟨a.1, a.2.1⟩))
    have hU : ∀ a : U, e (B.sect z ⟨a.1, a.2.1⟩) ∉ Wsp := fun a =>
      hFZ _ (by rw [π_sect]; exact a.2.2)
    have hh : StrictMono h := fun a b hab =>
      hρ _ (hU a) _ (hU b) (e.lt_iff_lt.2 (B.sect_strictMono z (show a.1 < b.1 from hab)))
    have hUc : #(Uᶜ : Set A) < κ := by
      refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) (small_union hA.aleph0_le hE hF)
      intro a ha
      by_cases har : a ∈ range B.π
      · exact Or.inr (by by_contra hn; exact ha ⟨har, hn⟩)
      · exact Or.inl fun x hx => har ⟨x, hx⟩
    have := hA.cosmall_rigid hUc hh ⟨B.π z, mem_range_self z, hz⟩
    simp only [h] at this
    rwa [sect_self] at this
  -- a good block strictly between two given points of `A`
  have hgood : ∀ c c' : A, c < c' → ∃ z, B.π z ∈ Ioo c c' ∧ B.π z ∉ F := by
    intro c c' hcc
    obtain ⟨d, hd1, hd2⟩ := nonempty_of_large hA.aleph0_le
      (large_diff hA.aleph0_le (hA.large _ _ hcc) (small_union hA.aleph0_le hE hF))
    have hne : ∃ z, B.π z = d := by
      by_contra hn; push Not at hn; exact hd2 (Or.inl hn)
    obtain ⟨z, rfl⟩ := hne
    exact ⟨z, hd1, fun h => hd2 (Or.inr h)⟩
  constructor
  · intro hlt
    obtain ⟨z, ⟨hz1, hz2⟩, hzF⟩ := hgood _ _ hlt
    have hzW := hFZ z hzF
    have h1 : t < e z := by
      by_contra hn
      have := hρm _ hzW _ ht (not_lt.1 hn)
      rw [hid z hzF] at this
      exact absurd hz1 (not_lt.2 this)
    exact h1.trans (e.lt_iff_lt.2 (B.lt_of_π_lt hz2))
  · intro hlt
    obtain ⟨z, ⟨hz1, hz2⟩, hzF⟩ := hgood _ _ hlt
    have hzW := hFZ z hzF
    have h1 : e z < t := by
      by_contra hn
      have := hρm _ ht _ hzW (not_lt.1 hn)
      rw [hid z hzF] at this
      exact absurd hz2 (not_lt.2 this)
    exact (e.lt_iff_lt.2 (B.lt_of_π_lt hz1)).trans h1

/-- **24.33(b), conclusion.**  In the setting of `block_position`, every point of `X` is
mapped either into the spacer or to an `A`-point with the same index. -/
theorem block_position_eq (B : BlockSys A P pos κ X) (hA : SR A κ) (hpos : StrictMono pos)
    (hd : PosDense pos) (hfull : ∀ a, pos a ∈ Ioo B.lo B.hi) {T : Type u} [LinearOrder T]
    (e : X ↪o T) {Wsp : Set T} (hWc : Wsp.OrdConnected) (hWs : Scattered Wsp) (ρ : T → A)
    (hρ : ∀ t ∈ Wspᶜ, ∀ t' ∈ Wspᶜ, t < t' → ρ t < ρ t') (y : X) :
    e y ∈ Wsp ∨ ρ (e y) = B.π y := by
  by_cases hy : e y ∈ Wsp
  · exact Or.inl hy
  · refine Or.inr ?_
    have h := B.block_position hA hpos hd hfull e hWc hWs ρ hρ y (e y) hy
    rcases lt_trichotomy (ρ (e y)) (B.π y) with h1 | h1 | h1
    · exact absurd (h.1 h1) (lt_irrefl _)
    · exact h1
    · exact absurd (h.2 h1) (lt_irrefl _)

end BlockSys

end Blocks

/-! ## The cross lemma 24.35 (order-theoretic core) -/

section Cross

variable {Y : Type v} {Y' : Type w} [LinearOrder Y] [LinearOrder Y']

/-- Lower sets of a linear order are totally ordered by inclusion. -/
theorem lowerSet_total {C D : Set Y} (hC : IsLowerSet C) (hD : IsLowerSet D) :
    C ⊆ D ∨ D ⊆ C := by
  by_contra h
  push Not at h
  obtain ⟨c, hcC, hcD⟩ := Set.not_subset.1 h.1
  obtain ⟨d, hdD, hdC⟩ := Set.not_subset.1 h.2
  rcases le_total c d with hcd | hdc
  · exact hcD (hD hcd hdD)
  · exact hdC (hC hdc hcC)

open Classical in
/-- The splitting embedding of 24.35(i): if `C' ⊆ e⁻¹[C]`, then
`Y' ↪o C + (Y' ∖ C')`. -/
noncomputable def crossEmbI (e : Y' ↪o Y) {C : Set Y} {C' : Set Y'} (hC : IsLowerSet C)
    (h : C' ⊆ e ⁻¹' C) : Y' ↪o (C ⊕ₗ (C'ᶜ : Set Y')) :=
  OrderEmbedding.ofStrictMono
    (fun y => if hy : e y ∈ C then toLex (Sum.inl ⟨e y, hy⟩)
      else toLex (Sum.inr ⟨y, fun hy' => hy (h hy')⟩)) <| by
    intro y y' hyy
    by_cases hy : e y ∈ C <;> by_cases hy' : e y' ∈ C
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inl_lt_inl_iff.2 (e.lt_iff_lt.2 hyy)
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inl_lt_inr _ _
    · exact absurd (hC (e.lt_iff_lt.2 hyy).le hy') hy
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inr_lt_inr_iff.2 hyy

open Classical in
/-- The splitting embedding of 24.35(ii): if `e⁻¹[C] ⊆ C'`, then
`Y' ↪o C' + (Y ∖ C)`. -/
noncomputable def crossEmbII (e : Y' ↪o Y) {C : Set Y} {C' : Set Y'} (hC' : IsLowerSet C')
    (h : e ⁻¹' C ⊆ C') : Y' ↪o (C' ⊕ₗ (Cᶜ : Set Y)) :=
  OrderEmbedding.ofStrictMono
    (fun y => if hy : y ∈ C' then toLex (Sum.inl ⟨y, hy⟩)
      else toLex (Sum.inr ⟨e y, fun hy' => hy (h hy')⟩)) <| by
    intro y y' hyy
    by_cases hy : y ∈ C' <;> by_cases hy' : y' ∈ C'
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inl_lt_inl_iff.2 hyy
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inl_lt_inr _ _
    · exact absurd (hC' hyy.le hy') hy
    · simp only [hy, hy', ↓reduceDIte]
      exact Sum.Lex.inr_lt_inr_iff.2 (e.lt_iff_lt.2 hyy)

/-- **Lemma 24.35(i), abstract form.**  Let `e : Y' ↪o Y`, `C = Y^p_1` an initial segment of
`Y` and `C' = Y'^q_1` an initial segment of `Y'`.  If `Y'` does not embed in
`C + (Y' ∖ C')` (in the report: by the cut bounds, `g`-transfer and GS), then
`e⁻¹[C] ⊊ C'`. -/
theorem cross_i (e : Y' ↪o Y) {C : Set Y} {C' : Set Y'} (hC : IsLowerSet C)
    (hC' : IsLowerSet C') (hno : IsEmpty (Y' ↪o (C ⊕ₗ (C'ᶜ : Set Y')))) : e ⁻¹' C ⊂ C' := by
  have hsub : ¬ C' ⊆ e ⁻¹' C := fun h => hno.false (crossEmbI e hC h)
  rcases lowerSet_total (hC.preimage e.monotone) hC' with h | h
  · exact ⟨h, hsub⟩
  · exact absurd h hsub

/-- **Lemma 24.35(ii), abstract form.**  With `C' = Y'^p_1` and `C = Y^q_1`: if `Y'` does
not embed in `C' + (Y ∖ C)`, then `C' ⊊ e⁻¹[C]`. -/
theorem cross_ii (e : Y' ↪o Y) {C : Set Y} {C' : Set Y'} (hC : IsLowerSet C)
    (hC' : IsLowerSet C') (hno : IsEmpty (Y' ↪o (C' ⊕ₗ (Cᶜ : Set Y)))) : C' ⊂ e ⁻¹' C := by
  have hsub : ¬ e ⁻¹' C ⊆ C' := fun h => hno.false (crossEmbII e hC' h)
  rcases lowerSet_total (hC.preimage e.monotone) hC' with h | h
  · exact absurd h hsub
  · exact ⟨h, hsub⟩

/-- **(M)** (24.35 with `X = X'`, `e = id`): if `Y` does not embed in `C_p + (Y ∖ C_q)`,
then `C_p ⊊ C_q`. -/
theorem cross_M {C D : Set Y} (hC : IsLowerSet C) (hD : IsLowerSet D)
    (hno : IsEmpty (Y ↪o (C ⊕ₗ (Dᶜ : Set Y)))) : C ⊂ D := by
  simpa using cross_i ((OrderIso.refl Y).toOrderEmbedding) hC hD hno

end Cross

/-! ## Cut systems and the cut map `φ` (24.35–24.36) -/

section CutMap

variable {P : Type v} [CompleteLinearOrder P] {Y : Type w} [LinearOrder Y]

/-- A cut system on `Y` over the open interval `(lo, hi)` of positions: for each position
`p` an initial segment `Y^p_1 = cut p` (with `Y^p_2` its complement), increasing in `p`
on `(lo, hi)` (property (M) of 24.35). -/
structure CutSys (P : Type v) [CompleteLinearOrder P] (Y : Type w) [LinearOrder Y] where
  lo : P
  hi : P
  lo_lt_hi : lo < hi
  cut : P → Set Y
  lower : ∀ p, IsLowerSet (cut p)
  mono : ∀ p q, p ∈ Ioo lo hi → q ∈ Ioo lo hi → p < q → cut p ⊂ cut q

namespace CutSys

/-- The cut map `φ_X(y) = sup ({lo} ∪ {p ∈ (lo,hi) : y ∈ Y^p_2})`. -/
noncomputable def φ (c : CutSys P Y) (y : Y) : P :=
  sSup (insert c.lo {p | p ∈ Ioo c.lo c.hi ∧ y ∉ c.cut p})

theorem lo_le_φ (c : CutSys P Y) (y : Y) : c.lo ≤ c.φ y :=
  le_sSup (mem_insert _ _)

theorem φ_le_hi (c : CutSys P Y) (y : Y) : c.φ y ≤ c.hi := by
  refine sSup_le ?_
  rintro p (rfl | ⟨⟨-, hp⟩, -⟩)
  · exact c.lo_lt_hi.le
  · exact hp.le

/-- (φ1), first half: `φ(y) < p ⇒ y ∈ Y^p_1`. -/
theorem mem_cut_of_φ_lt (c : CutSys P Y) {y : Y} {p : P} (hp : p ∈ Ioo c.lo c.hi)
    (h : c.φ y < p) : y ∈ c.cut p := by
  by_contra hy
  exact absurd (le_sSup (s := insert c.lo {p | p ∈ Ioo c.lo c.hi ∧ y ∉ c.cut p})
    (mem_insert_of_mem _ ⟨hp, hy⟩)) (not_le.2 h)

/-- (φ1), second half: `p < φ(y) ⇒ y ∈ Y^p_2`. -/
theorem not_mem_cut_of_lt_φ (c : CutSys P Y) {y : Y} {p : P} (hp : p ∈ Ioo c.lo c.hi)
    (h : p < c.φ y) : y ∉ c.cut p := by
  obtain ⟨q, hq, hpq⟩ := lt_sSup_iff.1 h
  rcases hq with rfl | ⟨hqI, hyq⟩
  · exact absurd hp.1 (not_lt.2 hpq.le)
  · exact fun hy => hyq (subset_of_ssubset (c.mono p q hp hqI hpq) hy)

/-- (φ2): `φ` is monotone. -/
theorem φ_mono (c : CutSys P Y) : Monotone c.φ := by
  intro y y' hyy
  refine sSup_le_sSup ?_
  rintro p (rfl | ⟨hp, hy⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨hp, fun hy' => hy (c.lower p hyy hy')⟩

/-- (φ3): the image of `φ` meets every `[p, q]` with `p < q` in `(lo, hi)`. -/
theorem exists_φ_mem (c : CutSys P Y) {p q : P} (hp : p ∈ Ioo c.lo c.hi)
    (hq : q ∈ Ioo c.lo c.hi) (hpq : p < q) : ∃ y, c.φ y ∈ Icc p q := by
  obtain ⟨y, hyq, hyp⟩ := Set.exists_of_ssubset (c.mono p q hp hq hpq)
  refine ⟨y, le_sSup (s := insert c.lo {p | p ∈ Ioo c.lo c.hi ∧ y ∉ c.cut p})
    (mem_insert_of_mem _ ⟨hp, hyp⟩), ?_⟩
  by_contra h
  exact c.not_mem_cut_of_lt_φ hq (not_le.1 h) hyq

/-- **Compatibility (Lemma 24.36).**  Let `e : Y' ↪o Y`, `c` a cut system on `Y`, `c'` one
on `Y'`, and `J = (max lo lo', min hi hi')`.  Assume the two inclusions of the cross lemma
24.35 for all `p < q` in `J`.  If `φ'(y) ∈ J` or `φ(e y) ∈ J`, then `φ(e y) = φ'(y)`. -/
theorem compat [DenselyOrdered P] {Y' : Type*} [LinearOrder Y'] (c : CutSys P Y)
    (c' : CutSys P Y') (e : Y' ↪o Y)
    (hi : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → e ⁻¹' c.cut p ⊆ c'.cut q)
    (hii : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → c'.cut p ⊆ e ⁻¹' c.cut q)
    (y : Y') (hy : c'.φ y ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) ∨
      c.φ (e y) ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi)) : c.φ (e y) = c'.φ y := by
  set J := Ioo (max c.lo c'.lo) (min c.hi c'.hi) with hJ
  set s := c'.φ y
  set s' := c.φ (e y)
  have hJI : ∀ r ∈ J, r ∈ Ioo c.lo c.hi := fun r hr =>
    ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hJI' : ∀ r ∈ J, r ∈ Ioo c'.lo c'.hi := fun r hr =>
    ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩
  -- two points of `J` strictly between `u < v`, when one of them lies in `J`
  have two : ∀ u v : P, u < v → (u ∈ J ∨ v ∈ J) → u ≤ max c.lo c'.lo ∨ True →
      ∃ p q, p ∈ J ∧ q ∈ J ∧ u < p ∧ p < q ∧ q < v := by
    intro u v huv huvJ _
    have hlo : max u (max c.lo c'.lo) < min v (min c.hi c'.hi) := by
      rcases huvJ with hu | hv
      · exact max_lt (lt_min huv hu.2) (lt_min (hu.1.trans huv) (hu.1.trans hu.2))
      · exact max_lt (lt_min huv (huv.trans hv.2)) (lt_min hv.1 (hv.1.trans hv.2))
    obtain ⟨p, hp1, hp2⟩ := exists_between hlo
    obtain ⟨q, hq1, hq2⟩ := exists_between hp2
    refine ⟨p, q, ⟨(le_max_right _ _).trans_lt hp1, hq1.trans (hq2.trans_le
      (min_le_right _ _))⟩, ⟨(le_max_right _ _).trans_lt (hp1.trans hq1),
      hq2.trans_le (min_le_right _ _)⟩, (le_max_left _ _).trans_lt hp1, hq1,
      hq2.trans_le (min_le_left _ _)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `s' < s`
    obtain ⟨p, q, hp, hq, h1, h2, h3⟩ := two s' s hlt (hy.symm) (Or.inr trivial)
    have hey : e y ∈ c.cut p := c.mem_cut_of_φ_lt (hJI p hp) h1
    exact c'.not_mem_cut_of_lt_φ (hJI' q hq) h3 (hi p q hp hq h2 hey)
  · -- `s < s'`
    obtain ⟨p, q, hp, hq, h1, h2, h3⟩ := two s s' hlt hy (Or.inr trivial)
    have hy' : y ∈ c'.cut p := c'.mem_cut_of_φ_lt (hJI' p hp) h1
    exact c.not_mem_cut_of_lt_φ (hJI q hq) h3 (hii p q hp hq h2 hy')

/-- **24.36 from the cross lemma.**  The hypotheses of `compat` follow from the
non-embeddability statements behind 24.35(i),(ii). -/
theorem compat_of_cross [DenselyOrdered P] {Y' : Type*} [LinearOrder Y'] (c : CutSys P Y)
    (c' : CutSys P Y') (e : Y' ↪o Y)
    (hnoI : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q →
      IsEmpty (Y' ↪o (c.cut p ⊕ₗ ((c'.cut q)ᶜ : Set Y'))))
    (hnoII : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q →
      IsEmpty (Y' ↪o (c'.cut p ⊕ₗ ((c.cut q)ᶜ : Set Y))))
    (y : Y') (hy : c'.φ y ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) ∨
      c.φ (e y) ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi)) : c.φ (e y) = c'.φ y :=
  c.compat c' e
    (fun p q hp hq hpq => subset_of_ssubset
      (cross_i e (c.lower p) (c'.lower q) (hnoI p q hp hq hpq)))
    (fun p q hp hq hpq => subset_of_ssubset
      (cross_ii e (c.lower q) (c'.lower p) (hnoII p q hp hq hpq))) y hy

/-- A cut system from the cross-lemma hypothesis with `e = id` (property (M)). -/
def ofCross (lo hi : P) (hlh : lo < hi) (cut : P → Set Y) (lower : ∀ p, IsLowerSet (cut p))
    (hno : ∀ p q, p ∈ Ioo lo hi → q ∈ Ioo lo hi → p < q →
      IsEmpty (Y ↪o (cut p ⊕ₗ ((cut q)ᶜ : Set Y)))) : CutSys P Y :=
  ⟨lo, hi, hlh, cut, lower, fun p q hp hq hpq => cross_M (lower p) (lower q) (hno p q hp hq hpq)⟩

/-- **Endpoint supplement of 24.36** (upper endpoint): if `hi' = hi` and `lo ≤ lo'`, then
`φ'(y) = hi` implies `φ(e y) = hi`. -/
theorem compat_hi [DenselyOrdered P] {Y' : Type*} [LinearOrder Y'] (c : CutSys P Y)
    (c' : CutSys P Y') (e : Y' ↪o Y) (hhi : c'.hi = c.hi) (hlo : c.lo ≤ c'.lo)
    (hi : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → e ⁻¹' c.cut p ⊆ c'.cut q)
    (hii : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → c'.cut p ⊆ e ⁻¹' c.cut q)
    (y : Y') (hy : c'.φ y = c'.hi) : c.φ (e y) = c.hi := by
  have hJ : Ioo (max c.lo c'.lo) (min c.hi c'.hi) = Ioo c'.lo c.hi := by
    rw [max_eq_right hlo, hhi, min_self]
  refine le_antisymm (c.φ_le_hi _) ?_
  by_contra hlt
  push Not at hlt
  have hlo' : c'.lo < c.hi := hhi ▸ c'.lo_lt_hi
  obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hlt hlo')
  obtain ⟨q, hq1, hq2⟩ := exists_between hr2
  obtain ⟨q', hq1', hq2'⟩ := exists_between hq2
  have hrq : c'.lo < q := (le_max_right _ _).trans_lt (hr1.trans hq1)
  obtain ⟨z, hz1, hz2⟩ := c'.exists_φ_mem ⟨hrq, hhi ▸ hq2⟩ ⟨hrq.trans hq1', hhi ▸ hq2'⟩ hq1'
  have hzy : z < y := by
    by_contra hn
    have := c'.φ_mono (not_lt.1 hn)
    rw [hy, hhi] at this
    exact absurd (hz2.trans_lt hq2') (not_lt.2 this)
  have hzJ : c'.φ z ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) := by
    rw [hJ]; exact ⟨hrq.trans_le hz1, hz2.trans_lt hq2'⟩
  have heq := c.compat c' e hi hii z (Or.inl hzJ)
  have hmono := c.φ_mono (e.lt_iff_lt.2 hzy).le
  rw [heq] at hmono
  have : r < c.φ (e y) := hq1.trans_le (hz1.trans hmono)
  exact absurd ((le_max_left _ _).trans_lt hr1) (not_lt.2 this.le)

/-- **Endpoint supplement of 24.36** (lower endpoint, mirror). -/
theorem compat_lo [DenselyOrdered P] {Y' : Type*} [LinearOrder Y'] (c : CutSys P Y)
    (c' : CutSys P Y') (e : Y' ↪o Y) (hlo : c'.lo = c.lo) (hhi : c'.hi ≤ c.hi)
    (hi : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → e ⁻¹' c.cut p ⊆ c'.cut q)
    (hii : ∀ p q, p ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) →
      q ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) → p < q → c'.cut p ⊆ e ⁻¹' c.cut q)
    (y : Y') (hy : c'.φ y = c'.lo) : c.φ (e y) = c.lo := by
  have hJ : Ioo (max c.lo c'.lo) (min c.hi c'.hi) = Ioo c.lo c'.hi := by
    rw [min_eq_right hhi, hlo, max_self]
  refine le_antisymm ?_ (c.lo_le_φ _)
  by_contra hlt
  push Not at hlt
  have hhi' : c.lo < c'.hi := hlo ▸ c'.lo_lt_hi
  obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min hlt hhi')
  obtain ⟨q', hq1', hq2'⟩ := exists_between hr1
  obtain ⟨q, hq1, hq2⟩ := exists_between hq1'
  have hrq : q' < c'.hi := hq2'.trans (hr2.trans_le (min_le_right _ _))
  obtain ⟨z, hz1, hz2⟩ := c'.exists_φ_mem ⟨hlo ▸ hq1, hq2.trans hrq⟩ ⟨hlo ▸ hq1.trans hq2, hrq⟩
    hq2
  have hzy : y < z := by
    by_contra hn
    have := c'.φ_mono (not_lt.1 hn)
    rw [hy, hlo] at this
    exact absurd (hq1.trans_le hz1) (not_lt.2 this)
  have hzJ : c'.φ z ∈ Ioo (max c.lo c'.lo) (min c.hi c'.hi) := by
    rw [hJ]; exact ⟨hq1.trans_le hz1, hz2.trans_lt hrq⟩
  have heq := c.compat c' e hi hii z (Or.inl hzJ)
  have hmono := c.φ_mono (e.lt_iff_lt.2 hzy).le
  rw [heq] at hmono
  have : c.φ (e y) < r := (hmono.trans hz2).trans_lt hq2'
  exact absurd (hr2.trans_le (min_le_left _ _)) (not_lt.2 this.le)

/-- `e` maps fibres of `φ'` into fibres of `φ` wherever the two maps agree
("hence `F^{X'}_s ≤ F^X_s`" in 24.36). -/
def fibreEmb {Y' : Type*} [LinearOrder Y'] (c : CutSys P Y) (c' : CutSys P Y') (e : Y' ↪o Y)
    (s : P) (h : ∀ y, c'.φ y = s → c.φ (e y) = s) :
    {y : Y' // c'.φ y = s} ↪o {y : Y // c.φ y = s} :=
  OrderEmbedding.ofStrictMono (fun y => ⟨e y.1, h y.1 y.2⟩) fun _ _ hab =>
    e.lt_iff_lt.2 hab

end CutSys

/-! ## Gluing fibrewise embeddings (used in 24.38, 24.40, 24.41) -/

section Glue

variable {P : Type v} [LinearOrder P] {Y : Type w} [LinearOrder Y] {Y' : Type*}
  [LinearOrder Y']

/-- **Gluing.**  If `φ : Y → P` and `φ' : Y' → P` are monotone and every fibre of `φ'`
embeds in the corresponding fibre of `φ`, then `Y'` embeds in `Y`. -/
theorem glue (φ : Y → P) (φ' : Y' → P) (hφ : Monotone φ) (hφ' : Monotone φ')
    (f : ∀ s, {y' : Y' // φ' y' = s} ↪o {y : Y // φ y = s}) : Nonempty (Y' ↪o Y) := by
  let g : Y' → Y := fun y => (f (φ' y) ⟨y, rfl⟩).1
  have hg : ∀ y s (h : φ' y = s), g y = (f s ⟨y, h⟩).1 := by
    intro y s h; subst h; rfl
  have hgφ : ∀ y, φ (g y) = φ' y := fun y => (f (φ' y) ⟨y, rfl⟩).2
  refine ⟨OrderEmbedding.ofStrictMono g fun y y' hyy => ?_⟩
  rcases (hφ' hyy.le).lt_or_eq with hlt | heq
  · by_contra hn
    have := hφ (not_lt.1 hn)
    rw [hgφ, hgφ] at this
    exact absurd hlt (not_lt.2 this)
  · rw [hg y (φ' y) rfl, hg y' (φ' y) heq.symm]
    exact (f (φ' y)).lt_iff_lt.2 (show (⟨y, rfl⟩ : {y' : Y' // φ' y' = φ' y}) < ⟨y', heq.symm⟩
      from hyy)

/-- If `φ : Y → P` is monotone and every position `pos a` (`pos` strictly increasing) is
a value of `φ`, then `A` embeds in `Y` (third step of the proof of 24.38). -/
theorem emb_of_fibres_nonempty {pos : A → P} (hpos : StrictMono pos) (φ : Y → P)
    (hφ : Monotone φ) (hne : ∀ a, ∃ y, φ y = pos a) : Nonempty (A ↪o Y) := by
  refine ⟨OrderEmbedding.ofStrictMono (fun a => Classical.choose (hne a)) fun a b hab => ?_⟩
  by_contra hn
  have := hφ (not_lt.1 hn)
  rw [Classical.choose_spec (hne a), Classical.choose_spec (hne b)] at this
  exact absurd (hpos hab) (not_lt.2 this)

/-- **24.38, last step, abstractly.**  If `φ : A → P` is monotone and every position
`pos a` is a value of `φ`, then `φ = pos` (by (R): the embedding `a ↦ y_a` is the
identity). -/
theorem SR.φ_eq_pos (hA : SR A κ) {pos : A → P} (hpos : StrictMono pos) (φ : A → P)
    (hφ : Monotone φ) (hne : ∀ a, ∃ y, φ y = pos a) (a : A) : φ a = pos a := by
  let f : A ↪o A := OrderEmbedding.ofStrictMono (fun a => Classical.choose (hne a))
    fun a b hab => by
      by_contra hn
      have := hφ (not_lt.1 hn)
      rw [Classical.choose_spec (hne a), Classical.choose_spec (hne b)] at this
      exact absurd (hpos hab) (not_lt.2 this)
  have h1 : Classical.choose (hne a) = a := hA.selfEmb_eq_id f a
  have h2 := Classical.choose_spec (hne a)
  rwa [h1] at h2

end Glue

end CutMap

end R19
