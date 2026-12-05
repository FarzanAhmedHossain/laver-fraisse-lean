import LOEmb.Laver.Main.FinSum
import LOEmb.Laver.Codes.BQO
import LOEmb.Laver.BQO.Trees

/-!
# Laver's theorem and Fraïssé's conjecture: Laver Thm 4.8, Cor 4.9

Blueprint §1 and §6, D5 (`LOEmb/Laver/Main/Theorem.lean`).

* `laver_core` / `laver` (Laver 1971, Thm 4.8 / Thm 1.1(a)): if `Q` is bqo, the class of
  `Q`-labelled σ-scattered linear orders is bqo under labelled embeddability. Proof: by Thm 4.7
  (`finSumK_of_sigmaScattered`) every such order is a finite sum of members of `𝒦(Q)`, i.e.
  `≡` the sum of a list of realized codes; realized codes are bqo (`rcode_bqo`, Cor. 4.4), so
  lists of them are bqo (`bqo_list`, Higman for bqo), and the list order maps to embeddability
  (`RCode.real_mono`, `lsum_le_lsum`). `laver` for `Q : Type v` follows from `laver_core` at
  `ULift Q`.
* `sigmaScattered_bqo`, `sigmaScattered_wqo`, `scattered_bqo` (Laver Cor. 4.9 / Thm 1.1(b)):
  the case `Q = PUnit`.
* `fraisse`, `fraisse'` (Fraïssé's conjecture, Laver's Thm 1.1 for countable orders): countable
  linear orders are wqo under embeddability.

The faithfulness statement §1 (d), `isBQO_iff_block` (the locally-constant bqo definition agrees
with Nash-Williams' block definition used by Laver), is proved in `BQO/Fronts`.
-/

universe u v w

namespace Laver

open LOEmb Cardinal QLO

/-- Transport `SublistForall₂ (≤)` along `RCode.real`. -/
private theorem sublistForall₂_map_real {Q : Type w} [Preorder Q] {l l' : List (RCode.{u} Q)}
    (h : List.SublistForall₂ (· ≤ ·) l l') :
    List.SublistForall₂ (· ≤ ·) (l.map RCode.real) (l'.map RCode.real) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (RCode.real_mono hab) ih
  | cons_right _ ih => exact .cons_right ih

/-- Laver Thm 4.8 for labels in the universe `Type (max (u+1) w)`. -/
theorem laver_core {Q : Type (max (u + 1) w)} [Preorder Q] (hQ : BQO Q) :
    BQO {Φ : QLO.{u} Q // SigmaScattered Φ.carrier} := by
  have hfs : ∀ Φ : {Φ : QLO.{u} Q // SigmaScattered Φ.carrier}, FinSumK Φ.1 := fun Φ =>
    finSumK_of_sigmaScattered.{u, w} (fun hR => rcode_bqo hR) hQ Φ.1 Φ.2
  choose lst hlst using hfs
  refine IsBQO.of_reflect lst (fun Φ Ψ h => ?_) (bqo_list (rcode_bqo hQ))
  have hm : List.SublistForall₂ (· ≤ ·) ((lst Φ).map RCode.real) ((lst Ψ).map RCode.real) :=
    sublistForall₂_map_real h
  show Φ.1 ≤ Ψ.1
  exact le_trans (hlst Φ).1 (le_trans (lsum_le_lsum hm) (hlst Ψ).2)

/-- (a) Laver's theorem: if `Q` is bqo then the `Q`-labelled σ-scattered linear orders
(carriers in `Type u`) are bqo under labelled embeddability. -/
theorem laver {Q : Type v} [Preorder Q] (hQ : BQO Q) :
    BQO {Φ : QLO.{u} Q // SigmaScattered Φ.carrier} :=
  IsBQO.of_reflect
    (fun Φ => (⟨Φ.val.relabel ULift.up, Φ.property⟩ :
      {Φ : QLO.{u} (ULift.{max (u + 1) v} Q) // SigmaScattered Φ.carrier}))
    (fun _ _ h => relabel_le_relabel (fun _ _ hab => hab) h)
    (laver_core.{u, v} (BQO.ulift hQ))

/-- (a') The wqo form of Laver's theorem. -/
theorem laver_wqo {Q : Type v} [Preorder Q] (hQ : BQO Q) :
    WellQuasiOrdered (fun Φ Ψ : {Φ : QLO.{u} Q // SigmaScattered Φ.carrier} => Φ.1 ≤ Ψ.1) :=
  IsBQO.wellQuasiOrdered (laver hQ)

/-- (b) σ-scattered linear orders are bqo under embeddability. -/
theorem sigmaScattered_bqo :
    IsBQO (fun A B : {L : LinOrd.{u} // SigmaScattered L} => Emb A.1 B.1) :=
  IsBQO.of_reflect
    (fun A => (⟨QLO.ofLO.{u} A.val (fun _ => PUnit.unit.{1}), A.property⟩ :
      {Φ : QLO.{u} PUnit.{1} // SigmaScattered Φ.carrier}))
    (fun _ _ h => emb_of_le _ _ h)
    (laver.{u, 0} (bqo_of_wellFoundedLT PUnit.{1}))

/-- (b) σ-scattered linear orders are wqo under embeddability. -/
theorem sigmaScattered_wqo :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // SigmaScattered L} => Emb A.1 B.1) :=
  IsBQO.wellQuasiOrdered sigmaScattered_bqo

/-- (b) Scattered linear orders are bqo under embeddability. -/
theorem scattered_bqo :
    IsBQO (fun A B : {L : LinOrd.{u} // Scattered L} => Emb A.1 B.1) :=
  IsBQO.of_reflect (fun A => ⟨A.val, Scattered.sigmaScattered A.property⟩) (fun _ _ h => h)
    sigmaScattered_bqo

/-- (c) Fraïssé's conjecture: countable linear orders are wqo under embeddability. -/
theorem fraisse :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // Countable L} => Emb A.1 B.1) :=
  IsBQO.wellQuasiOrdered <|
    IsBQO.of_reflect (fun A => ⟨A.val, @sigmaScattered_of_countable _ _ A.property⟩) (fun _ _ h => h)
      sigmaScattered_bqo

/-- (c') Fraïssé's conjecture, elementary form. -/
theorem fraisse' (L : ℕ → Type u) [∀ n, LinearOrder (L n)] [∀ n, Countable (L n)] :
    ∃ i j, i < j ∧ Emb (L i) (L j) :=
  fraisse (fun n => ⟨LinOrd.of (L n), inferInstanceAs (Countable (L n))⟩)

end Laver
