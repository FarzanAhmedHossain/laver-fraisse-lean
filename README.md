# Laver's theorem in Lean 4

A complete, `sorry`-free formalization in Lean 4 + Mathlib of

> R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. **93** (1971), 89–111.

## Main results (`LOEmb/Laver/Main/Theorem.lean`)

| Lean name | Statement |
|---|---|
| `Laver.laver` | If `Q` is a better-quasi-order, then `Q`-labelled σ-scattered linear orders are bqo under label-respecting embedding (any universes). |
| `Laver.laver_wqo` | The same class is well-quasi-ordered. |
| `Laver.sigmaScattered_bqo`, `Laver.sigmaScattered_wqo` | σ-scattered linear orders are bqo (hence wqo) under embeddability. |
| `Laver.scattered_bqo` | Scattered linear orders are bqo under embeddability. |
| `Laver.fraisse`, `Laver.fraisse'` | **Fraïssé's conjecture**: countable linear orders are well-quasi-ordered under embeddability. |

All of these depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (check with `#print axioms`).

## Definitions

- `LOEmb.Emb α β := Nonempty (α ↪o β)` (embeddability); `LOEmb.Scattered α := ¬ Emb ℚ α`.
- `Laver.SigmaScattered α`: `α` is a countable union of scattered subsets.
- `Laver.QLO Q`: a linear order with a labelling into `Q`, ordered by label-respecting embedding.
- `Laver.IsBQO r`: for every locally constant `f : (ℕ ↪o ℕ) → α` there is `X` with `r (f X) (f (shift X))` (Simpson–Pequignot form); `Laver.isBQO_iff_block` proves equivalence with the Nash-Williams block/barrier form.

## Structure

- `LOEmb/Laver/BQO/` – bqo theory: clopen Ramsey (Nash-Williams), fronts and blocks, the minimal bad array lemma (after Freund–Pakhomov–Soldà), bqo of well-founded labelled trees, Higman's lemma for bqo.
- `LOEmb/Laver/Order/` – labelled orders, scattered and σ-scattered orders, ordinal combinatorics, condensations, Hausdorff's theorem, a Galvin-type embedding theorem.
- `LOEmb/Laver/Codes/` – Laver's coding of orders by labelled trees.
- `LOEmb/Laver/Main/` – Laver's main induction (Theorems 4.3–4.8) and the final theorems.
- `LOEmb/Laver/BLUEPRINT.md` – the formalization blueprint, all deviations from it, and status.

The route follows Laver's architecture (Theorems 4.3–4.8) with three changes for formalizability: bqo is defined via locally constant maps; Laver's §2 (Nash-Williams' tree theorem) is replaced by the bqo-ness of well-founded labelled trees; Galvin's universal orders η_{αβ} are replaced by a "rich order" condition and a direct embedding theorem. See `BLUEPRINT.md` §0.

The other files in `LOEmb/` (`Basic`, `NSA`, `Sums`, `Absorb`, `Reduction`) formalize auxiliary results on embeddability of linear orders used in related work on automorphisms of the embeddability order.

## Building

```bash
lake exe cache get
lake build
```

Toolchain: see `lean-toolchain` (Lean v4.37.0-rc2, Mathlib at the matching tag).

## Acknowledgement

This formalization was developed with substantial assistance from AI systems; every proof is checked by the Lean kernel.
