/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Throughline.Contest
import Throughline.Hamilton
import Throughline.Luck
import Throughline.Segmentary
import Throughline.Threshold

/-!
# Throughline

Bridge theorems (namespace `Unification.Throughline`) that prove separately formalised
results in this repository, and in the upstream `nine-fourths` library, to be instances
of one general lemma, or that one implies the other. The modules live under
`lean/Throughline/` rather than `lean/Unification/Throughline/` because the upstream
package already owns the `Unification` module root. See `docs/THROUGHLINE.md`.
-/
