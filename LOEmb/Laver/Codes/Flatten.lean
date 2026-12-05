import LOEmb.Laver.Codes.Embed

/-!
# Flattening codes of codes: Laver Lemma 4.6

Blueprint §5, C6 (`LOEmb/Laver/Codes/Flatten.lean`).

Laver 1971, Lemma 4.6: if `X ∈ 𝒦(𝒦(Q))` (considering `𝒦(Q)` as quasi-ordered under `≤`),
then the `Q`-type obtained by replacing every point of `X` by its label is in `𝒦(Q)`.

Here labels are realized codes `RCode Q`, a `RCode Q`-labelled order `Ξ` is expanded to the
`Q`-labelled order `expand Ξ = Σ_{x ∈ Ξ} (Ξ.lab x).real`, and a code `X` of codes is flattened
by replacing each leaf (a code `T`) by `T` itself (`Code.flatten`). Then `X` realizes `Ξ`
implies `X.flatten` realizes `expand Ξ` (`realizes_flatten`), and finite sums of members of
`𝒦(𝒦(Q))` expand to finite sums of members of `𝒦(Q)` (`FinSumK.flatten`). This is used in
Laver Thm 4.7, Case 3 (`Main/FinSum`).
-/

universe u v w

namespace Laver

open Cardinal QLO

variable {Q : Type w} [Preorder Q]

/-- Flatten a code whose leaves are realized codes. -/
def Code.flatten : Code.{u} (RCode.{u} Q) → Code.{u} Q
  | .leaf T => T.val
  | .node t I f => .node t I (fun i => Code.flatten (f i))

/-- Replace every point of `Ξ` by the chosen realizer of its label. -/
noncomputable def expand (Ξ : QLO.{u} (RCode.{u} Q)) : QLO.{u} Q :=
  QLO.sum Ξ.carrier (fun x => (Ξ.lab x).real)

theorem expand_mono {Ξ Ξ' : QLO.{u} (RCode.{u} Q)} (h : Ξ ≤ Ξ') : expand Ξ ≤ expand Ξ' := by
  obtain ⟨f, hf⟩ := h
  exact QLO.sum_le_sum f _ _ (fun x => RCode.real_mono (hf x))

theorem expand_lequiv {Ξ Ξ' : QLO.{u} (RCode.{u} Q)} (h : QLO.LEquiv Ξ Ξ') :
    QLO.LEquiv (expand Ξ) (expand Ξ') :=
  ⟨expand_mono h.1, expand_mono h.2⟩

theorem expand_sum {I : Type u} [LinearOrder I] (A : I → QLO.{u} (RCode.{u} Q)) :
    QLO.LIso (expand (QLO.sum I A)) (QLO.sum I (fun i => expand (A i))) := by
  exact QLO.sum_assoc (J := fun i => (A i).carrier) (fun i j => ((A i).lab j).real)

private theorem liso_of_strictMono' {Q' : Type w} {A B : QLO.{u} Q'}
    (f : A.carrier → B.carrier) (hf : StrictMono f)
    (hs : Function.Surjective f) (hl : ∀ x, B.lab (f x) = A.lab x) : QLO.LIso A B :=
  ⟨StrictMono.orderIsoOfSurjective f hf hs, hl⟩

private theorem expand_add (A B : QLO.{u} (RCode.{u} Q)) :
    QLO.LIso (expand (QLO.add A B)) (QLO.add (expand A) (expand B)) := by
  refine liso_of_strictMono' (A := expand (QLO.add A B)) (B := QLO.add (expand A) (expand B))
    (fun x => match x with
      | ⟨Sum.inl a, y⟩ => toLex (Sum.inl (toLex ⟨a, y⟩))
      | ⟨Sum.inr b, y⟩ => toLex (Sum.inr (toLex ⟨b, y⟩))) ?_ ?_ ?_
  · rintro ⟨(a | b), x⟩ ⟨(a' | b'), y⟩ h
    all_goals first
      | exact absurd h (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩); exact Sum.Lex.not_inr_lt_inl h)
      | exact Sum.Lex.inl_lt_inr _ _
      | (rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
         · first
           | exact Sum.Lex.inl_lt_inl_iff.2 (Sigma.Lex.left _ _ (Sum.Lex.inl_lt_inl_iff.1 h))
           | exact Sum.Lex.inr_lt_inr_iff.2 (Sigma.Lex.left _ _ (Sum.Lex.inr_lt_inr_iff.1 h))
         · first
           | exact Sum.Lex.inl_lt_inl_iff.2 (Sigma.Lex.right _ _ h)
           | exact Sum.Lex.inr_lt_inr_iff.2 (Sigma.Lex.right _ _ h))
  · rintro (⟨a, x⟩ | ⟨b, y⟩)
    · exact ⟨toLex ⟨toLex (Sum.inl a), x⟩, rfl⟩
    · exact ⟨toLex ⟨toLex (Sum.inr b), y⟩, rfl⟩
  · rintro ⟨(a | b), x⟩ <;> rfl

-- DEVIATION: the binder `(l)` is spelled out as `(l : List (QLO.{u} (RCode.{u} Q)))`.
theorem expand_lsum (l : List (QLO.{u} (RCode.{u} Q))) :
    QLO.LIso (expand (QLO.lsum l)) (QLO.lsum (l.map expand)) := by
  induction l with
  | nil =>
    have : IsEmpty (QLO.lsum ([] : List (QLO.{u} (RCode.{u} Q)))).carrier :=
      inferInstanceAs (IsEmpty PEmpty)
    exact QLO.sum_isEmpty _
  | cons A l ih =>
    exact (expand_add A (QLO.lsum l)).trans (QLO.LIso.add (QLO.LIso.refl _) ih)

theorem expand_pt (T : RCode.{u} Q) : QLO.LIso (expand (QLO.pt T)) T.real := by
  have : Subsingleton (QLO.pt.{u} T).carrier := inferInstanceAs (Subsingleton PUnit)
  exact QLO.sum_subsingleton (I := (QLO.pt.{u} T).carrier) PUnit.unit _

/-- Laver Lemma 4.6. -/
theorem realizes_flatten {X : Code.{u} (RCode.{u} Q)} {Ξ : QLO.{u} (RCode.{u} Q)}
    (h : Realizes X Ξ) : Realizes X.flatten (expand Ξ) := by
  induction X generalizing Ξ with
  | leaf T =>
    have h' : QLO.LEquiv Ξ (QLO.pt T) := h
    exact T.realizes.of_lequiv ((expand_lequiv h').trans (expand_pt T).lequiv).symm
  | node t I f ih =>
    cases t with
    | a κ =>
      obtain ⟨hκ, Θ, hΘ, e, hs, hu, hΞ⟩ := h
      refine ⟨hκ, fun i => expand (Θ i), fun i => ih i (hΘ i), e, hs, fun x x₀ => ?_,
        (expand_lequiv hΞ).trans (expand_sum _).lequiv⟩
      obtain ⟨y, hy, hle⟩ := hu x x₀
      exact ⟨y, hy, expand_mono hle⟩
    | b κ =>
      obtain ⟨hκ, Θ, hΘ, e, hs, hu, hΞ⟩ := h
      refine ⟨hκ, fun i => expand (Θ i), fun i => ih i (hΘ i), e, hs, fun x x₀ => ?_,
        (expand_lequiv hΞ).trans (expand_sum _).lequiv⟩
      obtain ⟨y, hy, hle⟩ := hu x x₀
      exact ⟨y, hy, expand_mono hle⟩
    | c α β =>
      obtain ⟨hα, hβ, Θ, hΘ, M, hM, hΞ, hU⟩ := h
      exact ⟨hα, hβ, fun i => expand (Θ i), fun i => ih i (hΘ i), M, hM,
        (expand_lequiv hΞ).trans (expand_sum _).lequiv,
        fun N hN => QLO.LEmb.mono (fun _ _ h => expand_mono h) (hU N hN)⟩

/-- Flattening a realized code of realized codes. -/
private noncomputable def RCode.flatten (R : RCode.{u} (RCode.{u} Q)) : RCode.{u} Q :=
  ⟨R.val.flatten, ⟨_, realizes_flatten R.realizes⟩⟩

private theorem RCode.flatten_real (R : RCode.{u} (RCode.{u} Q)) :
    QLO.LEquiv (expand R.real) (RCode.flatten R).real :=
  realizes_lequiv (realizes_flatten R.realizes) (RCode.flatten R).realizes

theorem FinSumK.flatten {Ξ : QLO.{u} (RCode.{u} Q)} (h : FinSumK Ξ) : FinSumK (expand Ξ) := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l.map RCode.flatten, ((expand_lequiv hl).trans (expand_lsum _).lequiv).trans ?_⟩
  apply QLO.lsum_lequiv
  rw [List.map_map, List.map_map]
  clear hl
  induction l with
  | nil => exact List.Forall₂.nil
  | cons R l ih => exact List.Forall₂.cons (RCode.flatten_real R) ih

end Laver
