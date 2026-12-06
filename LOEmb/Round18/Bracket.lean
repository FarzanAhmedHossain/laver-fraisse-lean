import LOEmb.Round17.ConeCap

/-!
# Round 18: bracket lemmas, part 1 (report 22.43 equality and mirror, 22.49, mirror of 23.29)

* `cap_eq` (22.43, equality): a normalized `f` satisfies `f(x + κ) = f(x) + κ` for regular `κ`
  with `κ ≰ x`; obtained from `cap_transfer` applied to `f` and to `f.symm`.
* `cap_eq_mirror` (mirror of 22.43): `f(κ* + x) = κ* + f(x)` for regular `κ` with `κ* ≰ x`.
* `simR_iff_cap` (ZFC core of 22.49): for `κ ≰ x, y` (κ regular), `x ∼_R y ↔ x + κ ≡ y + κ`.
* `fix_cap_iff_simR`, `fix_cap_iff_simL` (Lemma 22.49 and mirror), `RBR_iff_fix_caps`,
  `LBR_iff_fix_caps`, `BR_iff_fix_caps` (last sentence of 22.49).
* `tfae_23_29_mirror` (mirror of Theorem 23.29), `tfae_BR` (two-sided form).
-/

universe u

namespace LOEmb.Round18

open LOEmb LOEmb.Round14 LOEmb.Round15 LOEmb.Round17 Sum Ordinal Cardinal

/-! ### Admissibility -/

theorem not_phi_le_map {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {o : Ordinal.{u}}
    {x : LOP.{u}} (hx : ¬ phi o ≤ x) : ¬ phi o ≤ f x := by
  intro h
  have := f.symm.monotone h
  have hfo : f (phi o) = phi o := (hf o).1
  rw [(f.symm_apply_eq).2 hfo.symm, OrderIso.symm_apply_apply] at this
  exact hx this

theorem not_psi_le_map {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {o : Ordinal.{u}}
    {x : LOP.{u}} (hx : ¬ psi o ≤ x) : ¬ psi o ≤ f x := by
  intro h
  have := f.symm.monotone h
  have hfo : f (psi o) = psi o := (hf o).2
  rw [(f.symm_apply_eq).2 hfo.symm, OrderIso.symm_apply_apply] at this
  exact hx this

theorem not_phi_le_rev_iff {o : Ordinal.{u}} {x : LOP.{u}} :
    ¬ phi o ≤ LOP.rev x ↔ ¬ psi o ≤ x := by
  rw [← rev_psi, rev_le_rev_iff]

/-- `κ ≰ x` as soon as `|x| < κ`. -/
theorem not_phi_le_of_card_lt {κ : Cardinal.{u}} {x : LOP.{u}} (h : #x.rep < κ) :
    ¬ phi κ.ord ≤ x := fun h' =>
  absurd (card_lt_of_not_emb ((phi_le_iff _ _).1 h')) (not_le.2 h)

/-- `κ* ≰ x` as soon as `|x| < κ`. -/
theorem not_psi_le_of_card_lt {κ : Cardinal.{u}} {x : LOP.{u}} (h : #x.rep < κ) :
    ¬ psi κ.ord ≤ x := by
  intro h'
  rw [psi, LOP.mk_le_iff] at h'
  obtain ⟨e⟩ := h'
  have := Cardinal.mk_le_of_injective e.injective
  rw [show #((κ.ord.ToType)ᵒᵈ) = #κ.ord.ToType from rfl, Cardinal.mk_ord_toType] at this
  exact absurd this (not_le.2 h)

/-- A regular cardinal above `|x|` and `ℵ₀`. -/
theorem exists_regular_gt (x : LOP.{u}) : ∃ κ : Cardinal.{u}, κ.IsRegular ∧ #x.rep < κ :=
  ⟨Order.succ (ℵ₀ + #x.rep), Cardinal.isRegular_succ (le_add_right le_rfl),
    Order.lt_succ_of_le le_add_self⟩

/-! ### Lemma 22.43: equality and mirror -/

/-- **22.43 (equality).** For normalized `f`, regular `κ` and `κ ≰ x`:
`f(x + κ) = f(x) + κ`. -/
theorem cap_eq {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (x : LOP.{u}) (hx : ¬ phi κ.ord ≤ x) :
    f (padd x (phi κ.ord)) = padd (f x) (phi κ.ord) := by
  refine le_antisymm ?_ (cap_transfer hf hκ x hx)
  have h := cap_transfer hf.symm hκ (f x) (not_phi_le_map hf hx)
  rw [OrderIso.symm_apply_apply] at h
  have := f.monotone h
  rwa [OrderIso.apply_symm_apply] at this

/-- **22.43, mirror (equality).** For normalized `f`, regular `κ` and `κ* ≰ x`:
`f(κ* + x) = κ* + f(x)`. -/
theorem cap_eq_mirror {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (x : LOP.{u}) (hx : ¬ psi κ.ord ≤ x) :
    f (padd (psi κ.ord) x) = padd (psi κ.ord) (f x) := by
  have h := cap_eq (fixesOrdinals_conjRev hf) hκ (LOP.rev x) (not_phi_le_rev_iff.2 hx)
  rw [conjRev_apply, conjRev_apply, rev_padd, rev_rev, rev_phi] at h
  apply LOP.rev.injective
  rw [h, rev_padd, rev_psi]

/-- **22.43, mirror (transfer inequality).** -/
theorem cap_transfer_mirror {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (x : LOP.{u}) (hx : ¬ psi κ.ord ≤ x) :
    padd (psi κ.ord) (f x) ≤ f (padd (psi κ.ord) x) :=
  (cap_eq_mirror hf hκ x hx).ge

/-! ### Lemma 22.49 -/

/-- A well-ordered `F` into which `κ` does not embed embeds into `κ`. -/
theorem emb_ord_of_wf {κ : Cardinal.{u}} {F : Type u} [LinearOrder F] [WellFoundedLT F]
    (hF : ¬ Emb κ.ord.ToType F) : Emb F κ.ord.ToType := by
  rw [← LOP.mk_le_mk, mk_eq_phi]
  change phi _ ≤ phi _
  rw [phi_le_phi]
  by_contra h
  rw [not_le] at h
  apply hF
  have := phi_le_phi.2 h.le
  rw [← mk_eq_phi] at this
  exact LOP.mk_le_mk.1 this

/-- If `κ ≰ x` and `x ≤ y + γ` then `x ≤ y + κ`. -/
theorem le_padd_cap_of_le_padd {κ : Cardinal.{u}} {x y : LOP.{u}} {γ : Ordinal.{u}}
    (hx : ¬ phi κ.ord ≤ x) (h : x ≤ padd y (phi γ)) : x ≤ padd y (phi κ.ord) := by
  rw [padd_phi, LOP.le_mk_iff] at h ⊢
  obtain ⟨e⟩ := h
  have hwf : WellFoundedLT (trace e) := wellFoundedLT_of_emb (emb_trace e)
  have hK : Emb (trace e) κ.ord.ToType := by
    apply emb_ord_of_wf
    intro h'
    exact hx ((phi_le_iff _ _).2 (h'.trans (Emb.ofStrictMono (fun z => (z : x.rep))
      fun _ _ h => h)))
  have hsplit := equi_split_upper (trace e) (isUpperSet_trace e)
  exact hsplit.1.trans ((emb_compl_trace e).sum hK)

/-- **ZFC core of 22.49.** For regular `κ` with `κ ≰ x` and `κ ≰ y`:
`x ∼_R y ↔ x + κ ≡ y + κ`. -/
theorem simR_iff_cap {κ : Cardinal.{u}} (hκ : κ.IsRegular) {x y : LOP.{u}}
    (hx : ¬ phi κ.ord ≤ x) (hy : ¬ phi κ.ord ≤ y) :
    SimR x y ↔ padd x (phi κ.ord) = padd y (phi κ.ord) := by
  have key : ∀ {a b : LOP.{u}}, ¬ phi κ.ord ≤ a → ¬ phi κ.ord ≤ b →
      (∃ γ : Ordinal.{u}, a ≤ padd b (phi γ)) → padd a (phi κ.ord) ≤ padd b (phi κ.ord) := by
    intro a b ha hb ⟨γ, hγ⟩
    have h1 := le_padd_cap_of_le_padd ha hγ
    rw [padd_phi, LOP.mk_le_iff]
    refine cap_min hκ (fun h => ha ((phi_le_iff _ _).2 h)) ((LOP.le_iff _ _).1 h1)
      ((phi_le_iff _ _).1 (le_padd_right b (phi κ.ord))) ?_
    intro h
    have hZ : Emb (padd b (phi κ.ord)).rep (b.rep ⊕ₗ κ.ord.ToType) :=
      (LOP.le_mk_iff _).1 (le_of_eq (padd_phi b κ.ord))
    exact cap_mem hκ (fun h' => hb ((phi_le_iff _ _).2 h')) (h.trans hZ)
  constructor
  · intro h
    exact le_antisymm (key hx hy h.1) (key hy hx h.2)
  · intro h
    refine ⟨⟨κ.ord, ?_⟩, ⟨κ.ord, ?_⟩⟩
    · exact (le_padd_left x _).trans h.le
    · exact (le_padd_left y _).trans h.ge

/-- **Lemma 22.49.** For normalized `f`, regular `κ` and `κ ≰ x`:
`f(x + κ) = x + κ ↔ f(x) ∼_R x`. -/
theorem fix_cap_iff_simR {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {x : LOP.{u}} (hx : ¬ phi κ.ord ≤ x) :
    f (padd x (phi κ.ord)) = padd x (phi κ.ord) ↔ SimR (f x) x := by
  rw [cap_eq hf hκ x hx]
  exact (simR_iff_cap hκ (not_phi_le_map hf hx) hx).symm

/-- **Lemma 22.49, mirror.** For normalized `f`, regular `κ` and `κ* ≰ x`:
`f(κ* + x) = κ* + x ↔ f(x) ∼_L x`. -/
theorem fix_cap_iff_simL {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {x : LOP.{u}} (hx : ¬ psi κ.ord ≤ x) :
    f (padd (psi κ.ord) x) = padd (psi κ.ord) x ↔ SimL (f x) x := by
  rw [cap_eq_mirror hf hκ x hx, simL_iff,
    simR_iff_cap hκ (not_phi_le_rev_iff.2 (not_psi_le_map hf hx)) (not_phi_le_rev_iff.2 hx),
    ← LOP.rev.injective.eq_iff, rev_padd, rev_padd, rev_psi]

/-- **22.49, last sentence (R side).** A normalized `f` is R-bracket-rigid iff it fixes every
`x + κ` with `κ` regular and `κ ≰ x`. -/
theorem RBR_iff_fix_caps {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    RBR f ↔ ∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ phi κ.ord ≤ x →
      f (padd x (phi κ.ord)) = padd x (phi κ.ord) := by
  constructor
  · intro h x κ hκ hx
    exact (fix_cap_iff_simR hf hκ hx).2 (h x)
  · intro h x
    obtain ⟨κ, hκ, hlt⟩ := exists_regular_gt x
    exact (fix_cap_iff_simR hf hκ (not_phi_le_of_card_lt hlt)).1
      (h x κ hκ (not_phi_le_of_card_lt hlt))

/-- **22.49, last sentence (L side).** -/
theorem LBR_iff_fix_caps {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    LBR f ↔ ∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ psi κ.ord ≤ x →
      f (padd (psi κ.ord) x) = padd (psi κ.ord) x := by
  constructor
  · intro h x κ hκ hx
    exact (fix_cap_iff_simL hf hκ hx).2 (h x)
  · intro h x
    obtain ⟨κ, hκ, hlt⟩ := exists_regular_gt x
    exact (fix_cap_iff_simL hf hκ (not_psi_le_of_card_lt hlt)).1
      (h x κ hκ (not_psi_le_of_card_lt hlt))

/-- **22.49, last sentence.** A normalized `f` is bracket-rigid iff it fixes every `x + κ`
(`κ ≰ x`) and every `κ* + x` (`κ* ≰ x`), `κ` regular. -/
theorem BR_iff_fix_caps {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    BR f ↔ (∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ phi κ.ord ≤ x →
      f (padd x (phi κ.ord)) = padd x (phi κ.ord)) ∧
      ∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ psi κ.ord ≤ x →
      f (padd (psi κ.ord) x) = padd (psi κ.ord) x :=
  and_congr (RBR_iff_fix_caps hf) (LBR_iff_fix_caps hf)

/-! ### Mirror of Theorem 23.29 -/

theorem SimL.symm {x y : LOP.{u}} (h : SimL x y) : SimL y x := ⟨h.2, h.1⟩

theorem LBR.symm {f : LOP.{u} ≃o LOP.{u}} (hf : LBR f) : LBR f.symm := by
  rw [lbr_iff_rbr_conj, ← conjRev_symm]
  exact ((lbr_iff_rbr_conj f).1 hf).symm

theorem BR.symm {f : LOP.{u} ≃o LOP.{u}} (hf : BR f) : BR f.symm := ⟨RBR.symm hf.1, LBR.symm hf.2⟩

theorem LOpenP_rat_padd (x : LOP.{u}) : LOpenP (padd ratP x) := by
  unfold LOpenP
  rw [rev_padd, rev_ratP]
  exact ROpenP_padd_rat _

/-- **Theorem 23.29, mirror.** For a normalized `f` the following are equivalent:
(a) `f` is L-bracket-rigid; (b) `f` fixes every L-open class; (c) `f(ℚ + x) = ℚ + x` for all
`x`; (d) for some `c`, `f(ℚ + w) = ℚ + w` for all `w ≥ c`. -/
theorem tfae_23_29_mirror {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    List.TFAE [LBR f, ∀ x, LOpenP x → f x = x, ∀ x, f (padd ratP x) = padd ratP x,
      ∃ c, ∀ w, c ≤ w → f (padd ratP w) = padd ratP w] := by
  tfae_have 1 → 2 := fun h x hx => h.fix_LOpen hx
  tfae_have 2 → 3 := fun h x => h _ (LOpenP_rat_padd x)
  tfae_have 3 → 4 := fun h => ⟨LOP.mk PEmpty, fun w _ => h w⟩
  tfae_have 4 → 1 := fun ⟨c, hc⟩ => LBR_of_cone hf c hc
  tfae_finish

/-- **Theorem 23.29, two-sided form** (with 22.49): for a normalized `f` the following are
equivalent: (a) `f` is bracket-rigid; (b) `f` fixes every R-open and every L-open class;
(c) `f` fixes every `x + ℚ` and every `ℚ + x`; (d) for some `c`, `f` fixes every `w + ℚ` and
`ℚ + w` with `w ≥ c`; (e) `f` fixes every `x + κ` and `κ* + x` with `κ` regular, `κ ≰ x`
(resp. `κ* ≰ x`). -/
theorem tfae_BR {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) :
    List.TFAE [BR f, (∀ x, ROpenP x → f x = x) ∧ (∀ x, LOpenP x → f x = x),
      (∀ x, f (padd x ratP) = padd x ratP) ∧ (∀ x, f (padd ratP x) = padd ratP x),
      ∃ c, (∀ w, c ≤ w → f (padd w ratP) = padd w ratP) ∧
        (∀ w, c ≤ w → f (padd ratP w) = padd ratP w),
      (∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ phi κ.ord ≤ x →
        f (padd x (phi κ.ord)) = padd x (phi κ.ord)) ∧
      ∀ (x : LOP.{u}) (κ : Cardinal.{u}), κ.IsRegular → ¬ psi κ.ord ≤ x →
        f (padd (psi κ.ord) x) = padd (psi κ.ord) x] := by
  tfae_have 1 → 2 := fun h => ⟨fun x hx => h.1.fix_ROpen hx, fun x hx => h.2.fix_LOpen hx⟩
  tfae_have 2 → 3 := fun h => ⟨fun x => h.1 _ (ROpenP_padd_rat x), fun x => h.2 _ (LOpenP_rat_padd x)⟩
  tfae_have 3 → 4 := fun h => ⟨LOP.mk PEmpty, fun w _ => h.1 w, fun w _ => h.2 w⟩
  tfae_have 4 → 1 := fun ⟨c, hR, hL⟩ => BR_of_cone hf c hR hL
  tfae_have 1 ↔ 5 := BR_iff_fix_caps hf
  tfae_finish


/-! ## Part 2 (23.34, 23.37, 24.16, 24.17) -/

/-! Part 2 notes:
# Round 18: bracket lemmas, part 2 (report 23.34, 23.37, 24.16, 24.17)

* `TSet X` = `T(X) = {p ∈ X : X_{≥p} is well-ordered}`; `RShape X` (the shape of 23.34:
  `T(X)` has a strictly decreasing coinitial `ω`-sequence), `RShapeP`, `LShapeP`.
* `RBR.shape_of_moved` (**23.34**) and `LBR.shape_of_moved` (mirror), relative to the explicit
  hypothesis `ScatRigid f` ((S): `f` fixes every scattered class).
* `eq_refl_of_BR` (**23.37**), relative to (S) and the explicit hypothesis `BRomega`.
* `fix_iff_sim_of_sigma`, `fix_iff_caps_of_sigma` (**24.16**), `BR.fix_sigma`,
  `fix_sigma_of_cone`, `fix_sigma_iff_caps`, `BR.not_sigma_of_moved`,
  `eq_refl_of_BR_ns` (**24.17 (a)–(d)**), relative to (S) and the explicit hypothesis
  `BRomegaSigma` (the "in particular" form of 24.14, which is not formalized).
-/


/-! ### `T(X)` and the shape of 23.34 -/

/-- `T(X) = {p : X_{≥p} is well-ordered}`. -/
def TSet (X : Type u) [LinearOrder X] : Set X := {p | (Set.Ici p).IsWF}

theorem wfLT_iff_isWF {X : Type u} [LinearOrder X] (s : Set X) : WellFoundedLT s ↔ s.IsWF :=
  ⟨fun h => ⟨fun a => h.1 a⟩, fun h => ⟨fun a => h.1 a⟩⟩

theorem TSet_upper {X : Type u} [LinearOrder X] : IsUpperSet (TSet X) := fun _ _ hpq hp =>
  Set.IsWF.mono hp (Set.Ici_subset_Ici.2 hpq)

/-- The shape of 23.34: `T(X)` carries a strictly decreasing coinitial `ω`-sequence. -/
def RShape (X : Type u) [LinearOrder X] : Prop :=
  ∃ s : ℕ → X, StrictAnti s ∧ (∀ n, s n ∈ TSet X) ∧ ∀ p ∈ TSet X, ∃ n, s n < p

/-- `RShape` gives: `T(X)` nonempty, without least element, every interval
`[s (n+1), s n)` well-ordered (so `T(X) ≅ Σ_{n∈ω*} A_n` with nonzero ordinals `A_n`). -/
theorem RShape.props {X : Type u} [LinearOrder X] (h : RShape X) :
    (TSet X).Nonempty ∧ (∀ p ∈ TSet X, ∃ q ∈ TSet X, q < p) := by
  obtain ⟨s, -, hs, hc⟩ := h
  exact ⟨⟨s 0, hs 0⟩, fun p hp => let ⟨n, hn⟩ := hc p hp; ⟨s n, hs n, hn⟩⟩

/-- Every representative of `x` has the shape of 23.34. -/
def RShapeP (x : LOP.{u}) : Prop :=
  ∀ (X : Type u) [LinearOrder X], LOP.mk X = x → RShape X

/-- Mirror shape: every representative of the reversal of `x` has the shape of 23.34. -/
def LShapeP (x : LOP.{u}) : Prop := RShapeP (LOP.rev x)

/-- Hypothesis (S) for `f`: every scattered class is fixed. -/
def ScatRigid (f : LOP.{u} ≃o LOP.{u}) : Prop := ∀ x : LOP.{u}, Scattered x.rep → f x = x

theorem ScatRigid.symm {f : LOP.{u} ≃o LOP.{u}} (h : ScatRigid f) : ScatRigid f.symm :=
  fun x hx => (f.symm_apply_eq).2 (h x hx).symm

theorem ROpen_of_TSet_empty {X : Type u} [LinearOrder X] (h : TSet X = ∅) : ROpen X := by
  intro F hF hne hwf
  obtain ⟨p, hp⟩ := hne
  have : p ∈ TSet X := by
    have h1 : F.IsWF := by
      have h2 := (wfLT_iff_isWF F).1 hwf
      exact h2
    exact h1.mono (fun q hq => hF hq hp)
  rw [h] at this
  exact this

theorem scattered_rep_mk {L : Type u} [LinearOrder L] : Scattered (LOP.mk L).rep ↔ Scattered L :=
  (equi_rep_mk L).scattered_iff

theorem scattered_rev_iff (x : LOP.{u}) : Scattered (LOP.rev x).rep ↔ Scattered x.rep := by
  rw [LOP.rev_apply, LOP.revf, scattered_rep_mk, scattered_dual_iff]

/-- If `f` moves `x` and fixes scattered classes, `f x` is not scattered either. -/
theorem not_scattered_map {f : LOP.{u} ≃o LOP.{u}} (hS : ScatRigid f) {x : LOP.{u}}
    (hx : ¬ Scattered x.rep) : ¬ Scattered (f x).rep := by
  intro h
  have h1 := hS _ h
  have h2 : f x = x := f.injective h1
  rw [h2] at h
  exact hx h

/-- A well-ordered upper set below a point of `T`: if `p₀` is the least element of `T(X)`,
then `X_{<p₀}` is R-open. -/
theorem ROpen_compl_of_least {X : Type u} [LinearOrder X] {p₀ : X} (hp₀ : p₀ ∈ TSet X)
    (hmin : ∀ q ∈ TSet X, p₀ ≤ q) : ROpen ((Set.Ici p₀)ᶜ : Set X) := by
  intro G hG hne hwf
  obtain ⟨g, hg⟩ := hne
  have hgT : (g : X) ∈ TSet X := by
    have hGwf : (Subtype.val '' G : Set X).IsWF := by
      rw [← wfLT_iff_isWF]
      exact wellFoundedLT_of_emb (Emb.ofStrictMono
        (fun z : (Subtype.val '' G : Set X) => (⟨⟨z.1, by
          obtain ⟨w, -, hw⟩ := z.2; rw [← hw]; exact w.2⟩, by
          obtain ⟨w, hw, hw'⟩ := z.2
          have : w = ⟨z.1, by rw [← hw']; exact w.2⟩ := Subtype.ext hw'
          rw [← this]; exact hw⟩ : G)) (fun a b h => h))
    refine (hGwf.union hp₀).mono ?_
    intro q hq
    by_cases hq0 : p₀ ≤ q
    · exact Or.inr hq0
    · left
      refine ⟨⟨q, hq0⟩, hG (show g ≤ (⟨q, hq0⟩ : ((Set.Ici p₀)ᶜ : Set X)) from hq) hg, rfl⟩
  have := hmin _ hgT
  exact g.2 this

/-! ### Corollary 23.34 -/

/-- **Corollary 23.34 (shape of moved types).** Let `f` be R-bracket-rigid and fix every
scattered class ((S), hypothesis). If `f x ≠ x`, then `x` is not scattered, `x + ω ≰ x`, and
every representative `X` of `x` has `T(X)` nonempty, without least element, of coinitiality `ω`.
(Normalization is not used beyond (S): ordinal tails, including ordinals, are covered by
`RBR.fix_tail` with possibly empty `v`.) -/
theorem RBR.shape_of_moved {f : LOP.{u} ≃o LOP.{u}} (hR : RBR f) (hS : ScatRigid f)
    {x : LOP.{u}} (hx : f x ≠ x) :
    ¬ Scattered x.rep ∧ ¬ padd x (phi ω) ≤ x ∧ RShapeP x := by
  refine ⟨fun h => hx (hS x h), fun h => hx (hR.fix_of_absorbs_omega h), ?_⟩
  intro X _ hX
  -- `T(X)` is nonempty
  by_cases hT : TSet X = ∅
  · exact absurd (hR.fix_ROpen ⟨X, inferInstance, ROpen_of_TSet_empty hT, hX⟩) hx
  -- `T(X)` has no least element
  have hnomin : ∀ p ∈ TSet X, ∃ q ∈ TSet X, q < p := by
    intro p hp
    by_contra hno
    push Not at hno
    set F : Set X := Set.Ici p
    have hFwf : WellFoundedLT F := (wfLT_iff_isWF _).2 hp
    have hV : ROpen ((Fᶜ : Set X)) := ROpen_compl_of_least hp hno
    have hsplit := equi_split_upper F (fun a b hab ha => le_trans (show p ≤ a from ha) hab)
    have heq : x = padd (LOP.mk (Fᶜ : Set X)) (phi (typeLT F)) := by
      rw [← hX, ← mk_eq_phi, padd_mk]
      exact LOP.mk_eq_mk hsplit.1 hsplit.2
    apply hx
    rw [heq]
    exact hR.fix_tail ⟨_, inferInstance, hV, rfl⟩ _
  obtain ⟨p₀, hp₀⟩ := Set.ne_empty_iff_nonempty.1 hT
  -- a strictly decreasing sequence in `T(X)`
  choose g hgT hglt using hnomin
  let t : ℕ → TSet X := fun n => Nat.rec ⟨p₀, hp₀⟩ (fun _ q => ⟨g q.1 q.2, hgT q.1 q.2⟩) n
  have ht : ∀ n, (t (n + 1)).1 < (t n).1 := fun n => by
    show g (t n).1 (t n).2 < (t n).1
    exact hglt _ _
  refine ⟨fun n => (t n).1, strictAnti_nat_of_succ_lt ht, fun n => (t n).2, ?_⟩
  intro p hp
  by_contra hno
  push Not at hno
  -- all `t n` lie in `X_{≥p}`, which is well-ordered
  exact Set.isWF_iff_no_descending_seq.1 hp (fun n => (t n).1) (strictAnti_nat_of_succ_lt ht)
    (fun n => Set.mem_Ici.2 (hno n))

/-- **Corollary 23.34, mirror.** Let `f` be L-bracket-rigid and fix every scattered class. If
`f x ≠ x`, then `x` is not scattered, `ω* + x ≰ x`, and every representative of the reversal
of `x` has the shape of 23.34. -/
theorem LBR.shape_of_moved {f : LOP.{u} ≃o LOP.{u}} (hL : LBR f) (hS : ScatRigid f)
    {x : LOP.{u}} (hx : f x ≠ x) :
    ¬ Scattered x.rep ∧ ¬ padd (psi ω) x ≤ x ∧ LShapeP x := by
  have hR : RBR (conjRev f) := (lbr_iff_rbr_conj f).1 hL
  have hS' : ScatRigid (conjRev f) := by
    intro y hy
    rw [conjRev_apply, hS _ ((scattered_rev_iff y).2 hy), rev_rev]
  have hx' : conjRev f (LOP.rev x) ≠ LOP.rev x := fun h => hx (fix_of_conj_fix f h)
  obtain ⟨h1, h2, h3⟩ := RBR.shape_of_moved hR hS' hx'
  refine ⟨fun h => h1 ((scattered_rev_iff x).2 h), fun h => h2 ?_, h3⟩
  rw [← rev_psi, ← rev_padd, rev_le_rev_iff]
  exact h

/-! ### 23.37: the reduction to (BR_ω) -/

/-- (BR_ω), as an explicit hypothesis (a conjecture in the report). -/
def BRomega : Prop :=
  ∀ x y : LOP.{u}, ¬ Scattered x.rep → ¬ Scattered y.rep →
    y ≤ padd x (phi ω) → x ≤ padd y (phi ω) → y ≤ padd (psi ω) x → x ≤ padd (psi ω) y → x = y

/-- **23.37.** Under (S) and (BR_ω), a bracket-rigid automorphism is the identity. -/
theorem eq_refl_of_BR {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    (hω : BRomega.{u}) : f = OrderIso.refl _ := by
  ext x
  change f x = x
  by_cases hx : Scattered x.rep
  · exact hS x hx
  have hfx := not_scattered_map hS hx
  obtain ⟨a1, a2⟩ := hBR.1.residue_omega x
  obtain ⟨b1, b2⟩ := hBR.2.residue_omega x
  exact (hω x (f x) hx hfx a1 a2 b1 b2).symm

/-! ### 24.16 and 24.17 -/

/-- The "in particular" form of 24.14 ((BR_ω) for σ-scattered pairs, through the brackets), as
an explicit hypothesis: it is proved informally in the report (two referees, on top of Lean
`lav_dec`), not in Lean. -/
def BRomegaSigma : Prop :=
  ∀ x y : LOP.{u}, x.SigmaScat → ¬ Scattered x.rep → ¬ Scattered y.rep →
    SimR x y → SimL x y → x = y

theorem simR_refl (x : LOP.{u}) : SimR x x :=
  ⟨⟨0, le_padd_left _ _⟩, ⟨0, le_padd_left _ _⟩⟩

theorem simL_refl (x : LOP.{u}) : SimL x x :=
  ⟨⟨0, le_padd_right _ _⟩, ⟨0, le_padd_right _ _⟩⟩

/-- **24.16, first equivalence** (relative to (S) and `BRomegaSigma`). For σ-scattered `x`:
`f x = x ↔ f x ∼_R x ∧ f x ∼_L x`. -/
theorem fix_iff_sim_of_sigma {f : LOP.{u} ≃o LOP.{u}} (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) {x : LOP.{u}} (hσ : x.SigmaScat) :
    f x = x ↔ SimR (f x) x ∧ SimL (f x) x := by
  constructor
  · intro h; rw [h]; exact ⟨simR_refl x, simL_refl x⟩
  · rintro ⟨hR, hL⟩
    by_cases hx : Scattered x.rep
    · exact hS x hx
    exact (hB x (f x) hσ hx (not_scattered_map hS hx) hR.symm hL.symm).symm

/-- **24.16, second equivalence** (normalized `f`; 22.49). For σ-scattered `x` and regular
`κ, λ > |x|`: `f x = x ↔ f(x + κ) = x + κ ∧ f(λ* + x) = λ* + x`. -/
theorem fix_iff_caps_of_sigma {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f)
    (hS : ScatRigid f) (hB : BRomegaSigma.{u}) {x : LOP.{u}} (hσ : x.SigmaScat)
    {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ.IsRegular) (hxκ : #x.rep < κ)
    (hxμ : #x.rep < μ) :
    f x = x ↔ f (padd x (phi κ.ord)) = padd x (phi κ.ord) ∧
      f (padd (psi μ.ord) x) = padd (psi μ.ord) x := by
  rw [fix_iff_sim_of_sigma hS hB hσ, fix_cap_iff_simR hf hκ (not_phi_le_of_card_lt hxκ),
    fix_cap_iff_simL hf hμ (not_psi_le_of_card_lt hxμ)]

/-- **24.17 (a).** A bracket-rigid `f` satisfying (S) fixes every σ-scattered class
(relative to `BRomegaSigma`). -/
theorem BR.fix_sigma {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) {x : LOP.{u}} (hσ : x.SigmaScat) : f x = x :=
  (fix_iff_sim_of_sigma hS hB hσ).2 ⟨hBR.1 x, hBR.2 x⟩

/-- **24.17 (a), cone form.** A normalized `f` satisfying (S) that fixes every `w + ℚ` and
`ℚ + w` with `w ≥ c` fixes every σ-scattered class (relative to `BRomegaSigma`). -/
theorem fix_sigma_of_cone {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) (c : LOP.{u})
    (hR : ∀ w, c ≤ w → f (padd w ratP) = padd w ratP)
    (hL : ∀ w, c ≤ w → f (padd ratP w) = padd ratP w) {x : LOP.{u}} (hσ : x.SigmaScat) :
    f x = x :=
  BR.fix_sigma (BR_of_cone hf c hR hL) hS hB hσ

theorem sigmaScattered_sum_br {A B : Type u} [LinearOrder A] [LinearOrder B]
    (hA : Laver.SigmaScattered A) (hB : Laver.SigmaScattered B) :
    Laver.SigmaScattered (A ⊕ₗ B) := by
  refine sigmaScattered_of_cover (fun n => match n with
    | 0 => Set.range (inlEmb A B) | _ + 1 => Set.range (inrEmb A B)) ?_ ?_
  · intro z
    rcases inl_or_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨0, a, rfl⟩
    · exact ⟨1, b, rfl⟩
  · intro n
    rcases n with _ | n
    · exact Laver.SigmaScattered.of_emb (Emb.ofIso (inlEmb A B).orderIso.symm) hA
    · exact Laver.SigmaScattered.of_emb (Emb.ofIso (inrEmb A B).orderIso.symm) hB

theorem sigmaScat_padd {p q : LOP.{u}} (hp : p.SigmaScat) (hq : q.SigmaScat) :
    (padd p q).SigmaScat :=
  LOP.sigmaScat_mk.2 (sigmaScattered_sum_br hp hq)

theorem sigmaScat_phi (o : Ordinal.{u}) : (phi o).SigmaScat :=
  LOP.sigmaScat_mk.2 (Laver.Scattered.sigmaScattered Laver.scattered_of_wellFoundedLT)

theorem sigmaScat_psi (o : Ordinal.{u}) : (psi o).SigmaScat :=
  LOP.sigmaScat_mk.2 (Laver.Scattered.sigmaScattered Laver.scattered_of_wellFoundedGT)

/-- **24.17 (b).** For normalized `f` satisfying (S) (and relative to `BRomegaSigma`): `f` fixes
every σ-scattered class iff it fixes every `x + κ` and `λ* + x` with `x` σ-scattered and
`κ, λ > |x|` regular. -/
theorem fix_sigma_iff_caps {f : LOP.{u} ≃o LOP.{u}} (hf : FixesOrdinals f) (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) :
    (∀ x : LOP.{u}, x.SigmaScat → f x = x) ↔
      ∀ x : LOP.{u}, x.SigmaScat → ∀ κ μ : Cardinal.{u}, κ.IsRegular → μ.IsRegular →
        #x.rep < κ → #x.rep < μ →
        f (padd x (phi κ.ord)) = padd x (phi κ.ord) ∧
          f (padd (psi μ.ord) x) = padd (psi μ.ord) x := by
  constructor
  · intro h x hσ κ μ _ _ _ _
    exact ⟨h _ (sigmaScat_padd hσ (sigmaScat_phi _)), h _ (sigmaScat_padd (sigmaScat_psi _) hσ)⟩
  · intro h x hσ
    obtain ⟨κ, hκ, hlt⟩ := exists_regular_gt x
    exact (fix_iff_caps_of_sigma hf hS hB hσ hκ hκ hlt hlt).2 (h x hσ κ κ hκ hκ hlt hlt)

/-- **24.17 (c).** If `f` is bracket-rigid, satisfies (S) and moves `x`, then neither `x` nor
`f x` is σ-scattered (relative to `BRomegaSigma`). -/
theorem BR.not_sigma_of_moved {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) {x : LOP.{u}} (hx : f x ≠ x) :
    ¬ x.SigmaScat ∧ ¬ (f x).SigmaScat := by
  refine ⟨fun h => hx (BR.fix_sigma hBR hS hB h), fun h => hx ?_⟩
  have := BR.fix_sigma (BR.symm hBR) hS.symm hB h
  rw [OrderIso.symm_apply_apply] at this
  exact this.symm

/-- (BR_ω^ns) of 24.17 (d), as an explicit hypothesis: (BR_ω) restricted to pairs of
non-σ-scattered classes both having the 23.34 shape and its mirror. -/
def BRomegaNS : Prop :=
  ∀ x y : LOP.{u}, ¬ x.SigmaScat → ¬ y.SigmaScat → RShapeP x → LShapeP x → RShapeP y →
    LShapeP y → y ≤ padd x (phi ω) → x ≤ padd y (phi ω) → y ≤ padd (psi ω) x →
    x ≤ padd (psi ω) y → x = y

/-- **24.17 (d).** Under (S), `BRomegaSigma` and (BR_ω^ns), a bracket-rigid `f` is the
identity. -/
theorem eq_refl_of_BR_ns {f : LOP.{u} ≃o LOP.{u}} (hBR : BR f) (hS : ScatRigid f)
    (hB : BRomegaSigma.{u}) (hns : BRomegaNS.{u}) : f = OrderIso.refl _ := by
  ext x
  change f x = x
  by_contra hx
  obtain ⟨hσx, hσy⟩ := BR.not_sigma_of_moved hBR hS hB hx
  obtain ⟨-, -, hRx⟩ := RBR.shape_of_moved hBR.1 hS hx
  obtain ⟨-, -, hLx⟩ := LBR.shape_of_moved hBR.2 hS hx
  have hy : f.symm (f x) ≠ f x := by
    rw [OrderIso.symm_apply_apply]; exact fun h => hx h.symm
  obtain ⟨-, -, hRy⟩ := RBR.shape_of_moved (RBR.symm hBR.1) hS.symm hy
  obtain ⟨-, -, hLy⟩ := LBR.shape_of_moved (LBR.symm hBR.2) hS.symm hy
  obtain ⟨a1, a2⟩ := hBR.1.residue_omega x
  obtain ⟨b1, b2⟩ := hBR.2.residue_omega x
  exact hx (hns x (f x) hσx hσy hRx hLx hRy hLy a1 a2 b1 b2).symm


/-! ## Part 3 (23.38, `P_κ`) -/

/-! Part 3 notes:
# Round 18: bracket lemmas, part 3 — Theorem 23.38 (`P_κ`, κ regular uncountable)

`Pk κ` is the subposet of `LOP` of classes of orders of cardinality `κ` (cardinality is a
`≡`-invariant, `cardP`, a local copy of Round 17 `LOP.card`). An automorphism of `P_κ` is `f : Pk κ ≃o Pk κ`.
Normalization is replaced by the explicit hypothesis `Pk.FixesCap κ f`: `f` fixes `[κ]` and
`[κ + 1]` (a consequence of `pkappa:ordinals`, which is not formalized). `x` is *admissible*
if `κ ≰ x`.

* `Pk.simR_of_cone` (**23.38 (i)**): if `f` fixes every `w + ℚ` with `w ∈ P_κ` above an
  admissible `c`, then `f x ∼_R x` for every admissible `x ∈ P_κ`.
* `Pk.fix_ROpen`, `Pk.residue_omega`, `Pk.fix_tail` (**23.38 (ii)**): under `f x ∼_R x` for all
  admissible `x`, `f` fixes admissible R-open classes, `f x ≤ x + ω` and `x ≤ f x + ω` for
  admissible `x`, and `f (v + β) = v + β` for admissible R-open `v` and `β < κ`.
-/

/-! ### Cardinality of a class (local copy of Round 17 `LOP.card`, to keep imports shallow) -/

theorem card_eq_of_equi' {L M : Type u} [LinearOrder L] [LinearOrder M] (e : Equi L M) :
    #L = #M := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := e
  exact le_antisymm (Cardinal.mk_le_of_injective f.injective)
    (Cardinal.mk_le_of_injective g.injective)

/-- The cardinality of (any representative of) a class; equal to Round 17 `LOP.card`. -/
noncomputable def cardP (p : LOP.{u}) : Cardinal.{u} := #p.rep

theorem cardP_mk (L : Type u) [LinearOrder L] : cardP (LOP.mk L) = #L :=
  card_eq_of_equi' ⟨(LOP.le_mk_iff _).1 le_rfl, (LOP.mk_le_iff _).1 le_rfl⟩

theorem cardP_rev (p : LOP.{u}) : cardP (LOP.rev p) = cardP p := by
  rw [LOP.rev_apply, LOP.revf, cardP_mk]
  rfl


/-! ### Cardinalities of classes -/

theorem card_padd (p q : LOP.{u}) : cardP (padd p q) = cardP p + cardP q := by
  rw [padd, cardP_mk, show #(Lex (p.rep ⊕ q.rep)) = #(p.rep ⊕ q.rep) from
    Cardinal.mk_congr toLex.symm, Cardinal.mk_sum]
  simp [cardP]

theorem card_phi (o : Ordinal.{u}) : cardP (phi o) = o.card := by
  rw [phi, cardP_mk]; simp

theorem card_ratP : cardP ratP.{u} = ℵ₀ := by
  rw [ratP, cardP_mk]; simp

theorem card_osoP : cardP osoP.{u} = ℵ₀ := by
  rw [osoP, cardP_mk, Cardinal.mk_uLift,
    show #OSO = #(ℕ × ℕᵒᵈ) from Cardinal.mk_congr toLex.symm]
  simp

theorem card_succ_cap (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    cardP (LOP.mk (κ.ord.ToType ⊕ₗ PUnit.{u + 1})) = κ := by
  rw [cardP_mk, show #(Lex (κ.ord.ToType ⊕ PUnit.{u + 1})) = #(κ.ord.ToType ⊕ PUnit.{u + 1})
    from Cardinal.mk_congr toLex.symm, Cardinal.mk_sum]
  simp only [mk_ord_toType, Cardinal.mk_punit, Cardinal.lift_id]
  exact Cardinal.add_one_of_aleph0_le hκ

/-! ### `P_κ` -/

/-- `P_κ`: classes of linear orders of cardinality `κ`. -/
abbrev Pk (κ : Cardinal.{u}) : Type (u + 1) := {p : LOP.{u} // cardP p = κ}

/-- Hypothesis: `f` fixes `[κ]` and `[κ + 1]` (from `pkappa:ordinals`). -/
def Pk.FixesCap (κ : Cardinal.{u}) (f : Pk κ ≃o Pk κ) : Prop :=
  ∀ p : Pk κ, (p.1 = phi κ.ord ∨ p.1 = LOP.mk (κ.ord.ToType ⊕ₗ PUnit.{u + 1})) → f p = p

theorem Pk.FixesCap.symm {κ : Cardinal.{u}} {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f) :
    Pk.FixesCap κ f.symm := fun p hp => (f.symm_apply_eq).2 (hf p hp).symm

section Pk

variable {κ : Cardinal.{u}}

theorem Pk.le_iff {p q : Pk κ} : p ≤ q ↔ p.1 ≤ q.1 := Iff.rfl

/-- Admissibility is preserved by `f` fixing `[κ]`. -/
theorem Pk.adm_map {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f) {x : Pk κ}
    (hx : ¬ phi κ.ord ≤ x.1) : ¬ phi κ.ord ≤ (f x).1 := by
  intro h
  let K : Pk κ := ⟨phi κ.ord, by rw [card_phi, Cardinal.card_ord]⟩
  have hK : f.symm K = K := hf.symm K (Or.inl rfl)
  have : f.symm K ≤ f.symm (f x) := f.symm.monotone (show K ≤ f x from h)
  rw [hK, OrderIso.symm_apply_apply] at this
  exact hx this

/-- **22.43 (c), transfer in `P_κ`.** -/
theorem Pk.cap_transfer (hκ : κ.IsRegular) {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f)
    (x xk : Pk κ) (hxk : xk.1 = padd x.1 (phi κ.ord)) (hx : ¬ phi κ.ord ≤ x.1) :
    padd (f x).1 (phi κ.ord) ≤ (f xk).1 := by
  have h0 := hκ.aleph0_le
  let K : Pk κ := ⟨phi κ.ord, by rw [card_phi, Cardinal.card_ord]⟩
  let S : Pk κ := ⟨LOP.mk (κ.ord.ToType ⊕ₗ PUnit.{u + 1}), card_succ_cap κ h0⟩
  have hfK : f K = K := hf K (Or.inl rfl)
  have hfS : f.symm S = S := hf.symm S (Or.inr rfl)
  have hmem : ¬ S ≤ xk := by
    change ¬ LOP.mk _ ≤ xk.1
    rw [hxk, padd_phi, LOP.mk_le_mk]
    exact cap_mem hκ (fun h => hx ((phi_le_iff _ _).2 h))
  have hz1 : f x ≤ f xk := f.monotone (show x.1 ≤ xk.1 by rw [hxk]; exact le_padd_left _ _)
  have hz2 : K ≤ f xk := by
    rw [← hfK]; exact f.monotone (show K.1 ≤ xk.1 by rw [hxk]; exact le_padd_right _ _)
  have hz3 : ¬ S ≤ f xk := by
    intro h
    have := f.symm.monotone h
    rw [hfS, OrderIso.symm_apply_apply] at this
    exact hmem this
  rw [padd_phi, LOP.mk_le_iff]
  refine cap_min hκ (fun h => Pk.adm_map hf hx ((phi_le_iff _ _).2 h))
    ((LOP.le_iff _ _).1 hz1) ((phi_le_iff _ _).1 hz2) ?_
  intro h
  exact hz3 ((LOP.mk_le_iff _).2 h)

/-- A regular `κ` embedded in `C + Q` with `|Q| < κ` embeds in `C`. -/
theorem emb_of_emb_sum_small (hκ : κ.IsRegular) {C Q : Type u} [LinearOrder C] [LinearOrder Q]
    (hQ : #Q < κ) (h : Emb κ.ord.ToType (C ⊕ₗ Q)) : Emb κ.ord.ToType C := by
  obtain ⟨e⟩ := h
  apply emb_left_of_trace_empty e
  by_contra hT
  have h1 := emb_of_isCofinal hκ _ (isCofinal_of_upper (isUpperSet_trace e)
    (Set.ne_empty_iff_nonempty.1 hT))
  have h2 := card_lt_of_not_emb (h1.trans (emb_trace e))
  exact absurd h2 (not_le.2 hQ)

/-- An uncountable regular `κ` embedded in `C + ℚ` embeds in `C`. -/
theorem emb_of_emb_sum_rat (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {C : Type u} [LinearOrder C]
    (h : Emb κ.ord.ToType (C ⊕ₗ ULift.{u} ℚ)) : Emb κ.ord.ToType C :=
  emb_of_emb_sum_small hκ (by simpa using hunc) h

/-- Admissibility is preserved by adding a small class on the right. -/
theorem adm_padd_small (hκ : κ.IsRegular) {x q : LOP.{u}} (hx : ¬ phi κ.ord ≤ x)
    (hq : cardP q < κ) : ¬ phi κ.ord ≤ padd x q := by
  intro h
  rw [phi_le_iff] at h
  have h' : Emb κ.ord.ToType (x.rep ⊕ₗ q.rep) := h.trans ((LOP.le_mk_iff _).1 le_rfl)
  exact hx ((phi_le_iff _ _).2 (emb_of_emb_sum_small hκ hq h'))

/-- One direction of the bracket from a fixed family `{w + ℚ : w ≥ c}` in `P_κ`. -/
theorem Pk.le_padd_of_cone (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCap κ f) (c : Pk κ) (hc : ¬ phi κ.ord ≤ c.1)
    (hcone : ∀ w : Pk κ, c ≤ w → ∀ z : Pk κ, z.1 = padd w.1 ratP → f z = z)
    (x : Pk κ) (hx : ¬ phi κ.ord ≤ x.1) : (f x).1 ≤ padd x.1 (phi κ.ord) := by
  classical
  have h0 := hκ.aleph0_le
  set K := κ.ord.ToType
  let xk : Pk κ := ⟨padd x.1 (phi κ.ord), by
    rw [card_padd, card_phi, Cardinal.card_ord, x.2, Cardinal.add_eq_self h0]⟩
  let w : Pk κ := ⟨padd xk.1 c.1, by rw [card_padd, xk.2, c.2, Cardinal.add_eq_self h0]⟩
  let z : Pk κ := ⟨padd w.1 ratP, by
    rw [card_padd, w.2, card_ratP, Cardinal.add_eq_left h0 h0]⟩
  have hz : f z = z := hcone w (le_padd_right xk.1 c.1) z rfl
  have h1 : padd (f x).1 (phi κ.ord) ≤ padd w.1 ratP := by
    refine (Pk.cap_transfer hκ hf x xk rfl hx).trans ?_
    change (f xk).1 ≤ z.1
    rw [← hz]
    exact f.monotone (show xk.1 ≤ z.1 from (le_padd_left _ c.1).trans (le_padd_left w.1 ratP))
  have hw : padd w.1 ratP = LOP.mk (((x.1.rep ⊕ₗ K) ⊕ₗ c.1.rep) ⊕ₗ ULift.{u} ℚ) := by
    change padd (padd (padd x.1 (phi κ.ord)) c.1) ratP = _
    rw [ratP, padd_phi, padd_mk_left, padd_mk]
  rw [hw, padd_phi, LOP.mk_le_mk] at h1
  obtain ⟨e0⟩ := h1
  let e : (f x).1.rep ⊕ₗ K ↪o (x.1.rep ⊕ₗ K) ⊕ₗ (c.1.rep ⊕ₗ ULift.{u} ℚ) :=
    e0.trans (OrderIso.sumLexAssoc _ _ _).toOrderEmbedding
  have hT : trace e = ∅ := by
    by_contra hT
    obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.1 hT
    let F : Set K := {k | toLex (inr k) ∈ trace e}
    have hFu : IsUpperSet F := fun k k' hkk' hk =>
      isUpperSet_trace e (Lex.inr_le_inr_iff.2 hkk') hk
    have : Nonempty K := by
      rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]; exact hκ.ne_zero
    have hFne : F.Nonempty := by
      rcases inl_or_inr t with ⟨y, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Classical.arbitrary K, isUpperSet_trace e (Lex.inl_le_inr _ _) ht⟩
      · exact ⟨k, ht⟩
    have h1 := emb_of_isCofinal hκ F (isCofinal_of_upper hFu hFne)
    have h2 : Emb F (trace e) :=
      Emb.ofStrictMono (fun k => ⟨toLex (inr (k : K)), k.2⟩)
        (fun _ _ h => Lex.inr_lt_inr_iff.2 h)
    have h3 := emb_of_emb_sum_rat hκ hunc ((h1.trans h2).trans (emb_trace e))
    exact hc ((phi_le_iff _ _).2 h3)
  have h4 : Emb (f x).1.rep (x.1.rep ⊕ₗ K) := emb_sum_left.trans (emb_left_of_trace_empty e hT)
  rw [padd_phi, LOP.le_mk_iff]
  exact h4

/-- **Theorem 23.38 (i).** Let `κ` be regular uncountable and `f ∈ Aut(P_κ)` fix `[κ]`, `[κ+1]`.
If for some admissible `c ∈ P_κ`, `f(w + ℚ) = w + ℚ` for all `w ∈ P_κ` with `w ≥ c`, then
`f(x) ∼_R x` for every admissible `x ∈ P_κ`. -/
theorem Pk.simR_of_cone (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCap κ f) (c : Pk κ) (hc : ¬ phi κ.ord ≤ c.1)
    (hcone : ∀ w : Pk κ, c ≤ w → ∀ z : Pk κ, z.1 = padd w.1 ratP → f z = z)
    (x : Pk κ) (hx : ¬ phi κ.ord ≤ x.1) : SimR (f x).1 x.1 := by
  have hcone' : ∀ w : Pk κ, c ≤ w → ∀ z : Pk κ, z.1 = padd w.1 ratP → f.symm z = z :=
    fun w hw z hz => (f.symm_apply_eq).2 (hcone w hw z hz).symm
  refine ⟨⟨κ.ord, Pk.le_padd_of_cone hκ hunc hf c hc hcone x hx⟩, ⟨κ.ord, ?_⟩⟩
  have := Pk.le_padd_of_cone hκ hunc hf.symm c hc hcone' (f x)
    (Pk.adm_map hf hx)
  rwa [OrderIso.symm_apply_apply] at this

/-! ### Theorem 23.38 (ii) -/

/-- The hypothesis of 23.38 (ii): `f x ∼_R x` for every admissible `x ∈ P_κ`. -/
def Pk.AdmSimR (κ : Cardinal.{u}) (f : Pk κ ≃o Pk κ) : Prop :=
  ∀ x : Pk κ, ¬ phi κ.ord ≤ x.1 → SimR (f x).1 x.1

theorem Pk.AdmSimR.symm {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f) (h : Pk.AdmSimR κ f) :
    Pk.AdmSimR κ f.symm := fun x hx => by
  have := h (f.symm x) (Pk.adm_map hf.symm hx)
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

/-- **23.38 (ii), first bullet.** `f` fixes every admissible R-open class of `P_κ`. -/
theorem Pk.fix_ROpen {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f) (h : Pk.AdmSimR κ f)
    {x : Pk κ} (hx : ¬ phi κ.ord ≤ x.1) (hxo : ROpenP x.1) : f x = x := by
  have h1 : x ≤ f x := by
    obtain ⟨γ, hγ⟩ := (h x hx).2
    exact hxo.le_of_le_padd_phi hγ
  have h2 : x ≤ f.symm x := by
    obtain ⟨γ, hγ⟩ := (Pk.AdmSimR.symm hf h x hx).2
    exact hxo.le_of_le_padd_phi hγ
  refine le_antisymm ?_ h1
  have := f.monotone h2
  rwa [OrderIso.apply_symm_apply] at this

/-- From `y ≤ x + ω*·ω` and `y ≤ x + γ`: `y ≤ x + ω` (the removal step of 23.32). -/
theorem le_padd_omega_of {x y : LOP.{u}} {γ : Ordinal.{u}} (h1 : y ≤ padd x osoP)
    (h2 : y ≤ padd x (phi γ)) : y ≤ padd x (phi ω) := by
  have e1 : Emb y.rep (x.rep ⊕ₗ ULift.{u} OSO) := by
    have : padd x osoP = LOP.mk (x.rep ⊕ₗ ULift.{u} OSO) := by
      conv_lhs => rw [← LOP.mk_rep x]
      exact padd_mk _ _
    rw [this] at h1
    exact (LOP.le_mk_iff _).1 h1
  have e2 : Emb y.rep (x.rep ⊕ₗ γ.ToType) := by
    rw [padd_phi] at h2
    exact (LOP.le_mk_iff _).1 h2
  obtain ⟨F, -, hF, hFO, hFγ⟩ := removal e1 e2
  have : WellFoundedLT F := wellFoundedLT_of_emb hFγ
  have hFN : Emb F (ULift.{u} ℕ) :=
    (emb_nat_of_wf_emb_oso (hFO.trans (Emb.ofStrictMono ULift.down fun _ _ h => h))).trans
      (Emb.ofStrictMono ULift.up fun _ _ h => h)
  rw [padd_phi_omega, ← LOP.mk_rep y, LOP.mk_le_mk]
  exact hF.trans (Emb.refl _ |>.sum hFN)

theorem Pk.le_padd_omega (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCap κ f) (h : Pk.AdmSimR κ f) {x : Pk κ} (hx : ¬ phi κ.ord ≤ x.1) :
    (f x).1 ≤ padd x.1 (phi ω) := by
  let xo : Pk κ := ⟨padd x.1 osoP, by
    rw [card_padd, x.2, card_osoP, Cardinal.add_eq_left hκ.aleph0_le hκ.aleph0_le]⟩
  have hxo : f xo = xo := Pk.fix_ROpen hf h
    (adm_padd_small hκ hx (by rw [card_osoP]; exact hunc)) (ROpenP_padd_oso x.1)
  have h1 : (f x).1 ≤ padd x.1 osoP := by
    change (f x).1 ≤ xo.1
    rw [← hxo]
    exact f.monotone (show x.1 ≤ xo.1 from le_padd_left _ _)
  obtain ⟨γ, h2⟩ := (h x hx).1
  exact le_padd_omega_of h1 h2

/-- **23.38 (ii), second bullet** (23.32 in `P_κ`). For admissible `x ∈ P_κ`:
`f x ≤ x + ω` and `x ≤ f x + ω`. -/
theorem Pk.residue_omega (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCap κ f) (h : Pk.AdmSimR κ f) {x : Pk κ} (hx : ¬ phi κ.ord ≤ x.1) :
    (f x).1 ≤ padd x.1 (phi ω) ∧ x.1 ≤ padd (f x).1 (phi ω) := by
  refine ⟨Pk.le_padd_omega hκ hunc hf h hx, ?_⟩
  have := Pk.le_padd_omega hκ hunc hf.symm (Pk.AdmSimR.symm hf h) (Pk.adm_map hf hx)
  rwa [OrderIso.symm_apply_apply] at this

/-- Step 1 of 23.33, isolated: if `v` is R-open, `v ≤ y` and `y ≤ (v + β) + γ`, then
`y = v + β'` for some ordinal `β'`. -/
theorem eq_tail_of_le {v y : LOP.{u}} (hv : ROpenP v) (hvy : v ≤ y) {β γ : Ordinal.{u}}
    (hy : y ≤ padd (padd v (phi β)) (phi γ)) : ∃ β' : Ordinal.{u}, y = padd v (phi β') := by
  obtain ⟨V, _, hV, rfl⟩ := hv
  have hxmk : padd (LOP.mk V) (phi β) = LOP.mk (V ⊕ₗ β.ToType) := padd_mk _ _
  rw [padd_phi, LOP.le_mk_iff] at hy
  have hγ' : Emb y.rep (V ⊕ₗ (β.ToType ⊕ₗ γ.ToType)) := by
    refine hy.trans ((Emb.sum_mono_left ?_).trans equi_sum_assoc.1)
    rw [hxmk]; exact (equi_rep_mk _).1
  obtain ⟨e⟩ := hγ'
  set F := trace e
  have hFwf : WellFoundedLT F := wellFoundedLT_of_emb (emb_trace e)
  have hc : Emb (Fᶜ : Set y.rep) V := emb_compl_trace e
  have hVy : Emb V y.rep := by rw [← LOP.mk_le_iff]; exact hvy
  have hsplit := equi_split_upper F (isUpperSet_trace e)
  have hVc : Emb V (Fᶜ : Set y.rep) := hV.emb_left (hVy.trans hsplit.1)
  refine ⟨typeLT F, ?_⟩
  rw [← mk_eq_phi, padd_mk]
  calc y = LOP.mk y.rep := (LOP.mk_rep _).symm
    _ = _ := LOP.mk_eq_mk (hsplit.1.trans (hc.sum_mono_left)) ((hVc.sum_mono_left).trans hsplit.2)

/-- `v + β'` is not above `κ` once `v` is admissible and `β' < κ`; conversely `κ ≤ v + β'` if
`κ ≤ β'`. -/
theorem lt_ord_of_adm_tail {κ : Cardinal.{u}} {v : LOP.{u}} {β : Ordinal.{u}}
    (h : ¬ phi κ.ord ≤ padd v (phi β)) : β < κ.ord := by
  by_contra hle
  rw [not_lt] at hle
  exact h ((phi_le_phi.2 hle).trans (le_padd_right _ _))

/-- **23.38 (ii), third bullet** (23.33 in `P_κ`). If `v` is admissible and R-open with
`|v| = κ`, then `f (v + β) = v + β` for every `β < κ`. -/
theorem Pk.fix_tail (hκ : κ.IsRegular) {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCap κ f)
    (h : Pk.AdmSimR κ f) (v : Pk κ) (hv : ¬ phi κ.ord ≤ v.1) (hvo : ROpenP v.1)
    (β : Ordinal.{u}) (hβ : β < κ.ord) (z : Pk κ) (hz : z.1 = padd v.1 (phi β)) : f z = z := by
  have hfv : f v = v := Pk.fix_ROpen hf h hv hvo
  have hfv' : f.symm v = v := (f.symm_apply_eq).2 hfv.symm
  -- admissibility of the tails
  have hadm : ∀ b : Ordinal.{u}, b < κ.ord → ¬ phi κ.ord ≤ padd v.1 (phi b) := fun b hb =>
    adm_padd_small hκ hv (by rw [card_phi]; exact Cardinal.lt_ord.1 hb)
  -- step 1 for `g ∈ {f, f⁻¹}`
  have step : ∀ g : Pk κ ≃o Pk κ, Pk.FixesCap κ g → Pk.AdmSimR κ g → g v = v →
      ∀ b, b < κ.ord → ∀ z : Pk κ, z.1 = padd v.1 (phi b) →
        ∃ b', b' < κ.ord ∧ (g z).1 = padd v.1 (phi b') := by
    intro g hg hgs hgv b hb z hz
    have hvz : v.1 ≤ (g z).1 := by
      rw [← hgv]; exact g.monotone (show v.1 ≤ z.1 by rw [hz]; exact le_padd_left _ _)
    obtain ⟨γ, hγ⟩ := (hgs z (by rw [hz]; exact hadm b hb)).1
    rw [hz] at hγ
    obtain ⟨b', hb'⟩ := eq_tail_of_le hvo hvz hγ
    refine ⟨b', ?_, hb'⟩
    apply lt_ord_of_adm_tail (v := v.1)
    rw [← hb']
    exact Pk.adm_map hg (by rw [hz]; exact hadm b hb)
  induction β using WellFoundedLT.induction generalizing z with
  | _ β ih =>
  obtain ⟨b1, hb1, h1⟩ := step f hf h hfv β hβ z hz
  obtain ⟨b2, hb2, h2⟩ := step f.symm hf.symm (Pk.AdmSimR.symm hf h) hfv' β hβ z hz
  have hmono : ∀ {a b : Ordinal.{u}}, a ≤ b → padd v.1 (phi a) ≤ padd v.1 (phi b) :=
    fun hab => padd_mono le_rfl (phi_le_phi.2 hab)
  rcases lt_or_ge b1 β with hlt | hge
  · have := ih b1 hlt hb1 (f z) h1
    exact f.injective this
  rcases lt_or_ge b2 β with hlt' | hge'
  · have := ih b2 hlt' hb2 (f.symm z) h2
    rw [OrderIso.apply_symm_apply] at this
    calc f z = f (f.symm z) := by rw [← this]
      _ = z := f.apply_symm_apply z
  · apply le_antisymm
    · have h3 : z ≤ f.symm z := by
        change z.1 ≤ (f.symm z).1
        rw [hz, h2]; exact hmono hge'
      have := f.monotone h3
      rwa [OrderIso.apply_symm_apply] at this
    · change z.1 ≤ (f z).1
      rw [hz, h1]; exact hmono hge

/-- **23.38 (iv).** A fixed cone above `c` gives the hypothesis of 23.38 (i). -/
theorem Pk.cone_hyp_of_fixed_cone {f : Pk κ ≃o Pk κ} (c : Pk κ)
    (h : ∀ z : Pk κ, c ≤ z → f z = z) :
    ∀ w : Pk κ, c ≤ w → ∀ z : Pk κ, z.1 = padd w.1 ratP → f z = z :=
  fun w hw z hz => h z (hw.trans (show w.1 ≤ z.1 by rw [hz]; exact le_padd_left _ _))

/-! ### Theorem 23.38 (iii): mirror statements, by conjugation with the reversal -/

/-- The reversal automorphism of `P_κ`. -/
noncomputable def Pk.rev (κ : Cardinal.{u}) : Pk κ ≃o Pk κ where
  toFun p := ⟨LOP.rev p.1, by rw [cardP_rev]; exact p.2⟩
  invFun p := ⟨LOP.rev p.1, by rw [cardP_rev]; exact p.2⟩
  left_inv p := Subtype.ext (LOP.revf_revf p.1)
  right_inv p := Subtype.ext (LOP.revf_revf p.1)
  map_rel_iff' := by
    intro p q
    exact LOP.rev.map_rel_iff (a := p.1) (b := q.1)

theorem Pk.rev_val (p : Pk κ) : (Pk.rev κ p).1 = LOP.rev p.1 := rfl

theorem Pk.rev_rev_apply (p : Pk κ) : Pk.rev κ (Pk.rev κ p) = p := Subtype.ext (Round15.rev_rev p.1)

/-- Conjugation by reversal in `P_κ`. -/
noncomputable def Pk.conjRev (f : Pk κ ≃o Pk κ) : Pk κ ≃o Pk κ :=
  (Pk.rev κ).trans (f.trans (Pk.rev κ))

theorem Pk.conjRev_val (f : Pk κ ≃o Pk κ) (p : Pk κ) :
    (Pk.conjRev f p).1 = LOP.rev (f (Pk.rev κ p)).1 := rfl

theorem Pk.fix_of_conj_fix (f : Pk κ ≃o Pk κ) {x : Pk κ}
    (h : Pk.conjRev f (Pk.rev κ x) = Pk.rev κ x) : f x = x := by
  have h' := congrArg Subtype.val h
  rw [Pk.conjRev_val, Pk.rev_rev_apply, Pk.rev_val] at h'
  exact Subtype.ext (LOP.rev.injective h')

/-- Hypothesis: `f` fixes `[κ*]` and `[(κ + 1)*]` (from `pkappa:ordinals`). -/
def Pk.FixesCapL (κ : Cardinal.{u}) (f : Pk κ ≃o Pk κ) : Prop :=
  ∀ p : Pk κ, (p.1 = psi κ.ord ∨ p.1 = LOP.rev (LOP.mk (κ.ord.ToType ⊕ₗ PUnit.{u + 1}))) →
    f p = p

theorem Pk.fixesCap_conjRev {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCapL κ f) :
    Pk.FixesCap κ (Pk.conjRev f) := by
  intro p hp
  apply Subtype.ext
  rw [Pk.conjRev_val, hf (Pk.rev κ p)]
  · exact Round15.rev_rev p.1
  · rcases hp with hp | hp
    · left; rw [Pk.rev_val, hp, rev_phi]
    · right; rw [Pk.rev_val, hp]

theorem not_psi_le_rev_iff {o : Ordinal.{u}} {x : LOP.{u}} :
    ¬ psi o ≤ LOP.rev x ↔ ¬ phi o ≤ x := by
  rw [← rev_phi, rev_le_rev_iff]

/-- **23.38 (iii), mirror of (i).** If `f` fixes `[κ*]`, `[(κ+1)*]` and every `ℚ + w` with
`w ∈ P_κ`, `w ≥ c` (`κ* ≰ c`), then `f x ∼_L x` for every `x ∈ P_κ` with `κ* ≰ x`. -/
theorem Pk.simL_of_cone (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCapL κ f) (c : Pk κ) (hc : ¬ psi κ.ord ≤ c.1)
    (hcone : ∀ w : Pk κ, c ≤ w → ∀ z : Pk κ, z.1 = padd ratP w.1 → f z = z)
    (x : Pk κ) (hx : ¬ psi κ.ord ≤ x.1) : SimL (f x).1 x.1 := by
  have hcone' : ∀ w : Pk κ, Pk.rev κ c ≤ w → ∀ z : Pk κ, z.1 = padd w.1 ratP →
      Pk.conjRev f z = z := by
    intro w hw z hz
    have hw' : c ≤ Pk.rev κ w := by
      have := (Pk.rev κ).monotone hw
      rwa [Pk.rev_rev_apply] at this
    have hfz : f (Pk.rev κ z) = Pk.rev κ z :=
      hcone (Pk.rev κ w) hw' (Pk.rev κ z) (by rw [Pk.rev_val, hz, rev_padd, rev_ratP]; rfl)
    apply Subtype.ext
    rw [Pk.conjRev_val, hfz, Pk.rev_val, Round15.rev_rev]
  have h := Pk.simR_of_cone hκ hunc (Pk.fixesCap_conjRev hf) (Pk.rev κ c)
    (not_phi_le_rev_iff.2 hc) hcone' (Pk.rev κ x) (not_phi_le_rev_iff.2 hx)
  rw [Pk.conjRev_val, Pk.rev_rev_apply, Pk.rev_val] at h
  rw [simL_iff]
  exact h

/-- The hypothesis of the mirror of 23.38 (ii): `f x ∼_L x` whenever `κ* ≰ x`. -/
def Pk.AdmSimL (κ : Cardinal.{u}) (f : Pk κ ≃o Pk κ) : Prop :=
  ∀ x : Pk κ, ¬ psi κ.ord ≤ x.1 → SimL (f x).1 x.1

theorem Pk.admSimR_conjRev {f : Pk κ ≃o Pk κ} (h : Pk.AdmSimL κ f) :
    Pk.AdmSimR κ (Pk.conjRev f) := by
  intro x hx
  have := h (Pk.rev κ x) (by rw [Pk.rev_val]; exact not_psi_le_rev_iff.2 hx)
  rw [simL_iff, Pk.rev_val, Round15.rev_rev] at this
  rw [Pk.conjRev_val]
  exact this

/-- **23.38 (iii), mirror of (ii), first bullet.** `f` fixes every L-open `x ∈ P_κ` with
`κ* ≰ x`. -/
theorem Pk.fix_LOpen {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCapL κ f) (h : Pk.AdmSimL κ f)
    {x : Pk κ} (hx : ¬ psi κ.ord ≤ x.1) (hxo : LOpenP x.1) : f x = x :=
  Pk.fix_of_conj_fix f (Pk.fix_ROpen (Pk.fixesCap_conjRev hf) (Pk.admSimR_conjRev h)
    (x := Pk.rev κ x) (not_phi_le_rev_iff.2 hx) hxo)

/-- **23.38 (iii), mirror of (ii), second bullet.** For `x ∈ P_κ` with `κ* ≰ x`:
`f x ≤ ω* + x` and `x ≤ ω* + f x`. -/
theorem Pk.residue_omega_mirror (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) {f : Pk κ ≃o Pk κ}
    (hf : Pk.FixesCapL κ f) (h : Pk.AdmSimL κ f) {x : Pk κ} (hx : ¬ psi κ.ord ≤ x.1) :
    (f x).1 ≤ padd (psi ω) x.1 ∧ x.1 ≤ padd (psi ω) (f x).1 := by
  have h' := Pk.residue_omega hκ hunc (Pk.fixesCap_conjRev hf) (Pk.admSimR_conjRev h)
    (x := Pk.rev κ x) (not_phi_le_rev_iff.2 hx)
  rw [Pk.conjRev_val, Pk.rev_rev_apply, Pk.rev_val] at h'
  constructor
  · rw [← rev_le_rev_iff, rev_padd, rev_psi]; exact h'.1
  · rw [← rev_le_rev_iff, rev_padd, rev_psi]; exact h'.2

/-- **23.38 (iii), mirror of (ii), third bullet.** If `w ∈ P_κ` is L-open with `κ* ≰ w`, then
`f (β* + w) = β* + w` for every `β < κ`. -/
theorem Pk.fix_tail_mirror (hκ : κ.IsRegular) {f : Pk κ ≃o Pk κ} (hf : Pk.FixesCapL κ f)
    (h : Pk.AdmSimL κ f) (w : Pk κ) (hw : ¬ psi κ.ord ≤ w.1) (hwo : LOpenP w.1)
    (β : Ordinal.{u}) (hβ : β < κ.ord) (z : Pk κ) (hz : z.1 = padd (psi β) w.1) : f z = z :=
  Pk.fix_of_conj_fix f (Pk.fix_tail hκ (Pk.fixesCap_conjRev hf) (Pk.admSimR_conjRev h)
    (Pk.rev κ w) (not_phi_le_rev_iff.2 hw) hwo β hβ (Pk.rev κ z)
    (by rw [Pk.rev_val, hz, rev_padd, rev_psi]; rfl))

end Pk

end LOEmb.Round18
