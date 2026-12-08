/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The polygyny threshold

Orians (1969, American Naturalist 103, 589–603 [verify]); Verner & Willson (1966, Ecology 47,
143–147 [verify]). Stated here as a model of
choice among men only; see `docs/FAMILY.md` for the human-societies framing (THESIS).

## Model (DEFINITION)

A woman chooses between (i) being the only wife of a man holding resources `q_u`, and
(ii) becoming the second wife of a man holding resources `q_m`. Her fitness is `F` of the
resources available to her, with `F` strictly increasing. Two forms of the cost of sharing:
* share form: as a co-wife she receives the share `φ ∈ (0, 1]` of `q_m`;
* additive form: as a co-wife her fitness is `F q_m - σ`, with sharing cost `σ ≥ 0`.

## Main results

* `polygyny_threshold_share` (PROVED): in the share form, co-wife is strictly better iff
  `q_m - q_u > (1 - φ) q_m`: the resource difference exceeds the resources lost to sharing.
* `polygyny_threshold_additive` (PROVED): in the additive form, with `q*` the resource level
  at which `F q* = F q_u + σ`, co-wife is strictly better iff `q_m > q*`. The polygyny
  threshold (the resource difference needed) is `q* - q_u`, and it is non-negative.
* `polygyny_threshold_linear` (PROVED): for `F q = a + b q`, `b > 0`, co-wife is strictly
  better iff `q_m - q_u > σ / b`.
-/

namespace Anthro.Family.PolygynyThreshold

noncomputable section

/-- PROVED. Share form: being a co-wife (share `φ` of `q_m`) beats being a sole wife (`q_u`)
iff the resource difference exceeds the resources lost to sharing, `(1 - φ) q_m`. -/
theorem polygyny_threshold_share {F : ℝ → ℝ} (hF : StrictMono F) (φ qu qm : ℝ) :
    F qu < F (φ * qm) ↔ (1 - φ) * qm < qm - qu := by
  rw [hF.lt_iff_lt]
  constructor <;> intro h <;> linarith

/-- PROVED. Additive form with threshold resource level `q*` (`F q* = F q_u + σ`): co-wife
is strictly better iff `q_m > q*`. -/
theorem polygyny_threshold_additive {F : ℝ → ℝ} (hF : StrictMono F) {qu qstar σ : ℝ}
    (hstar : F qstar = F qu + σ) (qm : ℝ) :
    F qu < F qm - σ ↔ qstar < qm := by
  rw [← (hF.lt_iff_lt : F qstar < F qm ↔ qstar < qm), hstar]
  constructor <;> intro h <;> linarith

/-- PROVED. The polygyny threshold is non-negative when the sharing cost is: `q_u ≤ q*`. -/
theorem threshold_nonneg {F : ℝ → ℝ} (hF : StrictMono F) {qu qstar σ : ℝ} (hσ : 0 ≤ σ)
    (hstar : F qstar = F qu + σ) : qu ≤ qstar := by
  rw [← hF.le_iff_le, hstar]
  linarith

/-- PROVED. Linear fitness `F q = a + b q`, `b > 0`: co-wife is strictly better iff the
resource difference exceeds `σ / b`. -/
theorem polygyny_threshold_linear {a b σ qu qm : ℝ} (hb : 0 < b) :
    a + b * qu < (a + b * qm) - σ ↔ σ / b < qm - qu := by
  rw [div_lt_iff₀ hb]
  constructor <;> intro h <;> nlinarith

end

end Anthro.Family.PolygynyThreshold
