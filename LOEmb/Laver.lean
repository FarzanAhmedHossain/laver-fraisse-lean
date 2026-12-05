import LOEmb.Laver.BQO.Basic
import LOEmb.Laver.BQO.Fronts
import LOEmb.Laver.BQO.MinBad
import LOEmb.Laver.BQO.Ramsey
import LOEmb.Laver.BQO.Trees
import LOEmb.Laver.BQO.WTree
import LOEmb.Laver.Codes.BQO
import LOEmb.Laver.Codes.Defs
import LOEmb.Laver.Codes.Embed
import LOEmb.Laver.Codes.Flatten
import LOEmb.Laver.Codes.Shuffle
import LOEmb.Laver.Codes.Unbounded
import LOEmb.Laver.Main.Decomp
import LOEmb.Laver.Main.FinSum
import LOEmb.Laver.Main.HClass
import LOEmb.Laver.Main.OrdSum
import LOEmb.Laver.Main.Theorem
import LOEmb.Laver.Order.Condense
import LOEmb.Laver.Order.Galvin
import LOEmb.Laver.Order.Hausdorff
import LOEmb.Laver.Order.Ordinals
import LOEmb.Laver.Order.QLO
import LOEmb.Laver.Order.Scattered

/-!
# Laver's theorem (umbrella module)

Imports every module of the Lean 4 formalization of R. Laver, "On Fraïssé's order type
conjecture", Ann. of Math. 93 (1971) 89–111; see `LOEmb/Laver/BLUEPRINT.md`.

The final theorems (`Laver.laver`, `Laver.laver_wqo`, `Laver.sigmaScattered_bqo`,
`Laver.sigmaScattered_wqo`, `Laver.scattered_bqo`, `Laver.fraisse`, `Laver.fraisse'`) are in
`LOEmb.Laver.Main.Theorem`; the faithfulness statement `Laver.isBQO_iff_block` is in
`LOEmb.Laver.BQO.Fronts`.
-/
