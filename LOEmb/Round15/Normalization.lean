import LOEmb.Round14.Invariance
import LOEmb.Reduction

/-!
# Normalization of automorphisms of `P` (paper, Theorem `thm:reduction:Pnorm`)

For an order automorphism `f : LOP.{u} ≃o LOP.{u}` of the bi-embeddability poset of linear
orders in `Type u`:

* `fixesOrdinals_of_fix_omega` : if `f [ω] = [ω]` then `f` fixes the class of every ordinal and
  of every reverse ordinal (`FixesOrdinals f`);
* `fixesOrdinals_or_rev` : `FixesOrdinals f ∨ FixesOrdinals (f.trans LOP.rev)`;
* `map_omega` : `f [ω] = [ω] ∨ f [ω] = [ω*]`;
* `sigmaScattered_invariant_uncond` : **Theorem 20.5(i) without hypothesis (N)**: every order
  automorphism of `LOP` preserves and reflects σ-scatteredness.

The proof uses: the chain part (`LOEmb.Reduction.chainPart`, elements whose principal down-set
is a chain) is automorphism invariant and consists exactly of the classes of ordinals and
reverse ordinals; the down-set of an ordinal class consists of ordinal classes; `[ω]` is not
below any reverse ordinal; and `[ω]` is the least ordinal class `p` whose strict down-set is
nonempty and has no greatest element (`LimP`).
-/

universe u

namespace LOEmb.Round15

open LOEmb LOEmb.Round14 LOEmb.Reduction Ordinal

/-- The class `[o]` of an ordinal. -/
noncomputable def phi (o : Ordinal.{u}) : LOP.{u} := LOP.mk o.ToType

/-- The class `[o*]` of a reverse ordinal. -/
noncomputable def psi (o : Ordinal.{u}) : LOP.{u} := LOP.mk (o.ToType)ᵒᵈ

/-! ### Basic facts about well-orders and embeddings -/

theorem wellFoundedLT_of_emb {L M : Type*} [LinearOrder L] [LinearOrder M] (h : Emb L M)
    [WellFoundedLT M] : WellFoundedLT L := by
  obtain ⟨f⟩ := h
  exact f.ltEmbedding.wellFounded'

theorem wellFoundedGT_of_emb {L M : Type*} [LinearOrder L] [LinearOrder M] (h : Emb L M)
    [WellFoundedGT M] : WellFoundedGT L := by
  have : WellFoundedLT Lᵒᵈ := wellFoundedLT_of_emb (M := Mᵒᵈ) h.dual
  exact this

theorem not_wellFoundedGT_ulift_nat : ¬ WellFoundedGT (ULift.{u} ℕ) := by
  intro h
  obtain ⟨m, -, hm⟩ := WellFounded.has_min h (Set.univ : Set (ULift.{u} ℕ)) ⟨⟨0⟩, trivial⟩
  exact hm ⟨m.down + 1⟩ trivial (show m.down < m.down + 1 from Nat.lt_succ_self _)

theorem emb_ulift_nat_of_not_wfGT (L : Type*) [LinearOrder L] (h : ¬ WellFoundedGT L) :
    Emb (ULift.{u} ℕ) L := by
  have h' : ¬ WellFounded (fun a b : L => a > b) := h
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at h'
  obtain ⟨⟨s, hs⟩⟩ := h'
  have hsm : StrictMono s := strictMono_nat_of_lt_succ hs
  exact Emb.ofStrictMono (fun n : ULift.{u} ℕ => s n.down) (fun a b hab => hsm hab)

theorem emb_ulift_nat_dual_of_not_wfLT (L : Type*) [LinearOrder L] (h : ¬ WellFoundedLT L) :
    Emb (ULift.{u} ℕ)ᵒᵈ L := by
  have : ¬ WellFoundedGT Lᵒᵈ := h
  exact emb_dual_left.2 (emb_ulift_nat_of_not_wfGT Lᵒᵈ this)

/-- A well-ordered `L` is order-isomorphic to `(typeLT L).ToType`. -/
theorem nonempty_iso_toType (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    Nonempty (L ≃o (typeLT L).ToType) := by
  have h : typeLT L = typeLT (typeLT L).ToType := (type_toType _).symm
  obtain ⟨e⟩ := Ordinal.type_eq.1 h
  exact ⟨OrderIso.ofRelIsoLT e⟩

theorem mk_eq_phi (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    LOP.mk L = phi (typeLT L) := by
  obtain ⟨e⟩ := nonempty_iso_toType L
  exact LOP.mk_eq_mk (Emb.ofIso e) (Emb.ofIso e.symm)

theorem phi_le_phi {a b : Ordinal.{u}} : phi a ≤ phi b ↔ a ≤ b := by
  unfold phi
  rw [LOP.mk_le_mk]
  conv_rhs => rw [← type_toType a, ← type_toType b]
  rw [Ordinal.type_le_iff']
  constructor
  · rintro ⟨f⟩; exact ⟨f.ltEmbedding⟩
  · rintro ⟨f⟩
    exact ⟨OrderEmbedding.ofStrictMono f (fun x y hxy => f.map_rel_iff.2 hxy)⟩

theorem phi_injective : Function.Injective phi.{u} := fun _ _ h =>
  le_antisymm (phi_le_phi.1 h.le) (phi_le_phi.1 h.ge)

theorem rev_phi (o : Ordinal.{u}) : LOP.rev (phi o) = psi o := LOP.revf_mk _

theorem rev_rev (p : LOP.{u}) : LOP.rev (LOP.rev p) = p := LOP.revf_revf p

theorem rev_psi (o : Ordinal.{u}) : LOP.rev (psi o) = phi o := by
  rw [← rev_phi, rev_rev]

theorem psi_le_psi {a b : Ordinal.{u}} : psi a ≤ psi b ↔ a ≤ b := by
  rw [← rev_phi, ← rev_phi, LOP.rev.le_iff_le, phi_le_phi]

theorem psi_injective : Function.Injective psi.{u} := fun _ _ h =>
  le_antisymm (psi_le_psi.1 h.le) (psi_le_psi.1 h.ge)

theorem phi_omega : phi.{u} ω = LOP.mk (ULift.{u} ℕ) := by
  rw [mk_eq_phi, type_lt_ulift, type_nat_lt, lift_omega0]

/-- Down-closure: everything below an ordinal class is an ordinal class. -/
theorem eq_phi_of_le_phi {p : LOP.{u}} {o : Ordinal.{u}} (h : p ≤ phi o) :
    ∃ a, a ≤ o ∧ p = phi a := by
  have he : Emb p.rep o.ToType := (LOP.le_mk_iff _).1 h
  have : WellFoundedLT p.rep := wellFoundedLT_of_emb he
  refine ⟨typeLT p.rep, ?_, ?_⟩
  · rw [← phi_le_phi, ← mk_eq_phi, LOP.mk_rep]; exact h
  · rw [← mk_eq_phi, LOP.mk_rep]

theorem eq_psi_of_le_psi {p : LOP.{u}} {o : Ordinal.{u}} (h : p ≤ psi o) :
    ∃ a, a ≤ o ∧ p = psi a := by
  have h' : LOP.rev p ≤ phi o := by rw [← rev_psi]; exact LOP.rev.monotone h
  obtain ⟨a, ha, hpa⟩ := eq_phi_of_le_phi h'
  refine ⟨a, ha, ?_⟩
  rw [← rev_phi, ← hpa, rev_rev]

theorem eq_phi_of_lt_phi {p : LOP.{u}} {o : Ordinal.{u}} (h : p < phi o) :
    ∃ a, a < o ∧ p = phi a := by
  obtain ⟨a, -, rfl⟩ := eq_phi_of_le_phi h.le
  exact ⟨a, lt_of_le_not_ge (phi_le_phi.1 h.le) (fun h' => h.not_ge (phi_le_phi.2 h')), rfl⟩

/-- `[ω]` is not below any reverse ordinal. -/
theorem not_phi_omega_le_psi (o : Ordinal.{u}) : ¬ phi.{u} ω ≤ psi o := by
  intro h
  rw [phi_omega, psi, LOP.mk_le_mk] at h
  exact not_wellFoundedGT_ulift_nat (wellFoundedGT_of_emb h)

/-! ### The chain part -/

theorem phi_mem_chainPart (o : Ordinal.{u}) : phi o ∈ chainPart LOP.{u} := by
  intro x hx y hy _
  obtain ⟨a, -, rfl⟩ := eq_phi_of_le_phi (show x ≤ phi o from hx)
  obtain ⟨b, -, rfl⟩ := eq_phi_of_le_phi (show y ≤ phi o from hy)
  rcases le_total a b with h | h
  · exact Or.inl (phi_le_phi.2 h)
  · exact Or.inr (phi_le_phi.2 h)

theorem psi_mem_chainPart (o : Ordinal.{u}) : psi o ∈ chainPart LOP.{u} := by
  intro x hx y hy _
  obtain ⟨a, -, rfl⟩ := eq_psi_of_le_psi (show x ≤ psi o from hx)
  obtain ⟨b, -, rfl⟩ := eq_psi_of_le_psi (show y ≤ psi o from hy)
  rcases le_total a b with h | h
  · exact Or.inl (psi_le_psi.2 h)
  · exact Or.inr (psi_le_psi.2 h)

/-- **Theorem `reduction:chain`** (the direction needed): an element whose principal down-set
is a chain is the class of an ordinal or of a reverse ordinal. -/
theorem eq_phi_or_psi_of_mem_chainPart {p : LOP.{u}} (hp : p ∈ chainPart LOP.{u}) :
    ∃ o, p = phi o ∨ p = psi o := by
  by_cases h1 : WellFoundedLT p.rep
  · exact ⟨typeLT p.rep, Or.inl (by rw [← mk_eq_phi p.rep, LOP.mk_rep])⟩
  by_cases h2 : WellFoundedGT p.rep
  · have : WellFoundedLT (p.rep)ᵒᵈ := h2
    refine ⟨typeLT (p.rep)ᵒᵈ, Or.inr ?_⟩
    rw [← rev_phi, ← mk_eq_phi (p.rep)ᵒᵈ, LOP.rev_apply]
    exact (LOP.revf_revf p).symm
  exfalso
  have e1 : LOP.mk (ULift.{u} ℕ) ≤ p := (LOP.mk_le_iff _).2 (emb_ulift_nat_of_not_wfGT _ h2)
  have e2 : LOP.mk (ULift.{u} ℕ)ᵒᵈ ≤ p := (LOP.mk_le_iff _).2 (emb_ulift_nat_dual_of_not_wfLT _ h1)
  have hwf : WellFoundedLT (ULift.{u} ℕ) :=
    wellFoundedLT_of_emb (M := ℕ) (Emb.ofStrictMono (fun x : ULift.{u} ℕ => x.down)
      (fun _ _ h => h))
  have hne : LOP.mk (ULift.{u} ℕ) ≠ LOP.mk (ULift.{u} ℕ)ᵒᵈ := by
    intro h
    have h' : LOP.mk (ULift.{u} ℕ) ≤ LOP.mk (ULift.{u} ℕ)ᵒᵈ := h.le
    rw [LOP.mk_le_mk] at h'
    exact not_wellFoundedGT_ulift_nat (wellFoundedGT_of_emb h')
  rcases hp e1 e2 hne with h | h
  · rw [LOP.mk_le_mk] at h
    exact not_wellFoundedGT_ulift_nat (wellFoundedGT_of_emb h)
  · rw [LOP.mk_le_mk] at h
    have h' : WellFoundedLT (ULift.{u} ℕ)ᵒᵈ := wellFoundedLT_of_emb h
    exact not_wellFoundedGT_ulift_nat h'

/-! ### Fixing a well-ordered family -/

/-- If `e` is an order embedding of the ordinals into a poset and `g`, `g⁻¹` both map the
range of `e` into itself, then `g` fixes the range of `e` pointwise. -/
theorem fixes_of_maps {Q : Type*} [PartialOrder Q] (e : Ordinal.{u} → Q)
    (he : ∀ a b, e a ≤ e b ↔ a ≤ b) (g : Q ≃o Q)
    (h1 : ∀ o, ∃ o', g (e o) = e o') (h2 : ∀ o, ∃ o', g.symm (e o) = e o') :
    ∀ o, g (e o) = e o := by
  have hinj : ∀ a b, e a = e b → a = b := fun a b h =>
    le_antisymm ((he a b).1 h.le) ((he b a).1 h.ge)
  have hlt : ∀ a b, e a < e b ↔ a < b := fun a b => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, he, he]
  choose h hh using h1
  choose h' hh' using h2
  have hm : StrictMono h := fun a b hab => by
    rw [← hlt, ← hh, ← hh]; exact g.lt_iff_lt.2 ((hlt a b).2 hab)
  have hm' : StrictMono h' := fun a b hab => by
    rw [← hlt, ← hh', ← hh']; exact g.symm.lt_iff_lt.2 ((hlt a b).2 hab)
  intro o
  have key : e o = e (h (h' o)) := by
    rw [← hh, ← hh', OrderIso.apply_symm_apply]
  have h3 : o = h (h' o) := hinj _ _ key
  have h4 : h' o = o := le_antisymm (le_of_le_of_eq hm.le_apply h3.symm) hm'.le_apply
  have h5 : g.symm (e o) = e o := by rw [hh', h4]
  calc g (e o) = g (g.symm (e o)) := by rw [h5]
    _ = e o := OrderIso.apply_symm_apply _ _

/-! ### Main normalization theorems -/

theorem mem_chainPart_iff_map (g : LOP.{u} ≃o LOP.{u}) (p : LOP.{u}) :
    g p ∈ chainPart LOP.{u} ↔ p ∈ chainPart LOP.{u} := mem_chainPart_map g p

/-- If `g [ω] = [ω]`, then `g` maps ordinal classes to ordinal classes. -/
theorem maps_phi (g : LOP.{u} ≃o LOP.{u}) (hg : g (phi ω) = phi ω) (o : Ordinal.{u}) :
    ∃ o', g (phi o) = phi o' := by
  rcases le_total o ω with h | h
  · have : g (phi o) ≤ phi ω := hg ▸ g.monotone (phi_le_phi.2 h)
    obtain ⟨a, -, ha⟩ := eq_phi_of_le_phi this
    exact ⟨a, ha⟩
  · obtain ⟨a, ha | ha⟩ := eq_phi_or_psi_of_mem_chainPart
      ((mem_chainPart_iff_map g _).2 (phi_mem_chainPart o))
    · exact ⟨a, ha⟩
    · exfalso
      have : phi ω ≤ g (phi o) := hg ▸ g.monotone (phi_le_phi.2 h)
      rw [ha] at this
      exact not_phi_omega_le_psi a this

/-- **Normalization, part 2.** An automorphism fixing `[ω]` fixes every ordinal and every
reverse ordinal. -/
theorem fixesOrdinals_of_fix_omega (g : LOP.{u} ≃o LOP.{u}) (hg : g (phi ω) = phi ω) :
    FixesOrdinals g := by
  have hg' : g.symm (phi ω) = phi ω := by rw [OrderIso.symm_apply_eq]; exact hg.symm
  have hphi : ∀ o, g (phi o) = phi o :=
    fixes_of_maps phi (fun _ _ => phi_le_phi) g (maps_phi g hg) (maps_phi g.symm hg')
  have hphi' : ∀ o, g.symm (phi o) = phi o := fun o => by
    rw [OrderIso.symm_apply_eq]; exact (hphi o).symm
  have mp : ∀ (k : LOP.{u} ≃o LOP.{u}), (∀ o, k.symm (phi o) = phi o) →
      ∀ o, ∃ o', k (psi o) = psi o' := by
    intro k hk o
    obtain ⟨a, ha | ha⟩ := eq_phi_or_psi_of_mem_chainPart
      ((mem_chainPart_iff_map k _).2 (psi_mem_chainPart o))
    · refine ⟨o, ?_⟩
      have : psi o = phi a := by rw [← hk a, ← ha, OrderIso.symm_apply_apply]
      rw [ha, ← this]
    · exact ⟨a, ha⟩
  have hpsi : ∀ o, g (psi o) = psi o :=
    fixes_of_maps psi (fun _ _ => psi_le_psi) g (mp g hphi')
      (mp g.symm (fun o => by simpa using hphi o))
  exact fun o => ⟨hphi o, hpsi o⟩

/-- Order-theoretic "limit" property: strict down-set nonempty without greatest element. -/
def LimP {Q : Type*} [Preorder Q] (p : Q) : Prop :=
  (∃ q, q < p) ∧ ∀ q, q < p → ∃ r, q < r ∧ r < p

theorem limP_map {Q : Type*} [Preorder Q] (g : Q ≃o Q) {p : Q} (hp : LimP p) : LimP (g p) := by
  obtain ⟨⟨q, hq⟩, h⟩ := hp
  refine ⟨⟨g q, g.lt_iff_lt.2 hq⟩, fun q' hq' => ?_⟩
  have : g.symm q' < p := by simpa using g.symm.lt_iff_lt.2 hq'
  obtain ⟨r, h1, h2⟩ := h _ this
  refine ⟨g r, ?_, g.lt_iff_lt.2 h2⟩
  simpa using g.lt_iff_lt.2 h1

theorem limP_phi_omega : LimP (phi.{u} ω) := by
  refine ⟨⟨phi 0, (phi_le_phi.2 omega0_pos.le).lt_of_ne
    (fun h => omega0_pos.ne (phi_injective h))⟩, fun q hq => ?_⟩
  obtain ⟨a, ha, rfl⟩ := eq_phi_of_lt_phi hq
  obtain ⟨n, rfl⟩ := lt_omega0.1 ha
  have hlt : ∀ a b : Ordinal.{u}, a < b → phi a < phi b := fun a b h =>
    lt_of_le_not_ge (phi_le_phi.2 h.le) (fun h' => h.not_ge (phi_le_phi.1 h'))
  refine ⟨phi ((n + 1 : ℕ) : Ordinal), hlt _ _ ?_, hlt _ _ (natCast_lt_omega0 _)⟩
  exact_mod_cast Nat.lt_succ_self n

theorem not_limP_phi_nat (n : ℕ) : ¬ LimP (phi.{u} (n : Ordinal)) := by
  rintro ⟨⟨q, hq⟩, h⟩
  cases n with
  | zero =>
    obtain ⟨a, ha, -⟩ := eq_phi_of_lt_phi hq
    simp at ha
  | succ m =>
    have hlt : phi (m : Ordinal.{u}) < phi ((m + 1 : ℕ) : Ordinal) :=
      lt_of_le_not_ge (phi_le_phi.2 (by exact_mod_cast Nat.le_succ m))
        (fun h' => absurd (phi_le_phi.1 h') (by exact_mod_cast Nat.not_succ_le_self m))
    obtain ⟨r, h1, h2⟩ := h _ hlt
    obtain ⟨b, hb, rfl⟩ := eq_phi_of_lt_phi h2
    have hb1 : (m : Ordinal) < b :=
      lt_of_le_not_ge (phi_le_phi.1 h1.le) (fun h' => h1.not_ge (phi_le_phi.2 h'))
    rw [Nat.cast_succ, Order.lt_add_one_iff] at hb
    exact absurd hb (not_le.2 hb1)

/-- If an automorphism sends `[ω]` to an ordinal class `[o]`, then `o = ω`. -/
theorem eq_omega_of_map (g : LOP.{u} ≃o LOP.{u}) {o : Ordinal.{u}} (hg : g (phi ω) = phi o) :
    o = ω := by
  rcases lt_trichotomy o ω with h | h | h
  · exfalso
    obtain ⟨n, rfl⟩ := lt_omega0.1 h
    have := limP_map g limP_phi_omega
    rw [hg] at this
    exact not_limP_phi_nat n this
  · exact h
  · exfalso
    have h1 : phi ω < g (phi ω) := by
      rw [hg]
      exact lt_of_le_not_ge (phi_le_phi.2 h.le) (fun h' => h.not_ge (phi_le_phi.1 h'))
    have h2 : g.symm (phi ω) < phi ω := by simpa using g.symm.lt_iff_lt.2 h1
    obtain ⟨a, ha, ha'⟩ := eq_phi_of_lt_phi h2
    obtain ⟨n, rfl⟩ := lt_omega0.1 ha
    have := limP_map g.symm limP_phi_omega
    rw [ha'] at this
    exact not_limP_phi_nat n this

/-- **Theorem `reduction:Pnorm`** (formal version). Every order automorphism `f` of `P = LOP`
either fixes every ordinal and every reverse ordinal, or `r ∘ f` does. -/
theorem fixesOrdinals_or_rev (f : LOP.{u} ≃o LOP.{u}) :
    FixesOrdinals f ∨ FixesOrdinals (f.trans LOP.rev) := by
  obtain ⟨o, ho | ho⟩ := eq_phi_or_psi_of_mem_chainPart
    ((mem_chainPart_iff_map f _).2 (phi_mem_chainPart ω))
  · left
    apply fixesOrdinals_of_fix_omega
    rw [ho, eq_omega_of_map f ho]
  · right
    have h : (f.trans LOP.rev) (phi ω) = phi o := by
      rw [OrderIso.trans_apply, ho, rev_psi]
    apply fixesOrdinals_of_fix_omega
    rw [h, eq_omega_of_map _ h]

/-- `f` permutes `{[ω], [ω*]}`. -/
theorem map_omega (f : LOP.{u} ≃o LOP.{u}) : f (phi ω) = phi ω ∨ f (phi ω) = psi ω := by
  rcases fixesOrdinals_or_rev f with h | h
  · exact Or.inl (h ω).1
  · right
    have := (h ω).1
    change LOP.rev (f (phi ω)) = phi ω at this
    rw [← rev_rev (f (phi ω)), this, rev_phi]

/-- Exactly one of the two cases occurs (`[ω] ≠ [ω*]`). -/
theorem phi_omega_ne_psi_omega : phi.{u} ω ≠ psi ω := fun h =>
  not_phi_omega_le_psi ω h.le

/-- **Theorem 20.5(i), unconditional.** Every order automorphism of the bi-embeddability poset
`P = LOP.{u}` preserves and reflects σ-scatteredness. -/
theorem sigmaScattered_invariant_uncond (f : LOP.{u} ≃o LOP.{u}) (p : LOP.{u}) :
    (f p).SigmaScat ↔ p.SigmaScat := by
  rcases fixesOrdinals_or_rev f with h | h
  · exact sigmaScattered_invariant f h p
  · have := sigmaScattered_invariant _ h p
    rwa [OrderIso.trans_apply, LOP.sigmaScat_rev] at this

/-- Image form: `f [M] = M` for the class `M` of σ-scattered types. -/
theorem image_sigmaScat_uncond (f : LOP.{u} ≃o LOP.{u}) :
    f '' {p | p.SigmaScat} = {p | p.SigmaScat} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (sigmaScattered_invariant_uncond f p).2 hp
  · intro hq
    refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
    change (f.symm q).SigmaScat
    rw [← sigmaScattered_invariant_uncond f, f.apply_symm_apply]
    exact hq

end LOEmb.Round15
