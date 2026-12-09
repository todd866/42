/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Unification.Spine.LeslieMatrix

/-!
# The discrete Euler–Lotka equation

A finite net-maternity schedule `m : Fin n → ℝ` gives, at age `x + 1` (ages start at one;
an age-zero term would be constant in `r` and break uniqueness), the expected number of
daughters born to a newborn female at that age (`m x = l x * b x`, survivorship times
age-specific fecundity). The characteristic (Euler–Lotka) equation is

  `∑ₓ m x · exp (-r · (x + 1)) = 1`,

and `R₀ = ∑ₓ m x` is the net reproductive rate.

## Main results

* `eulerLotka_existsUnique`: for a non-negative schedule with positive total, the equation has
  exactly one real root (BRIDGE: Euler 1760; Lotka 1907, Sharpe & Lotka 1911 [verify]; the
  discrete form as in standard demography texts, e.g. Caswell 2001 [verify]).
* `eulerLotka_root_pos_iff`, `eulerLotka_root_zero_iff`, `eulerLotka_root_neg_iff`:
  the root is positive, zero or negative exactly as `R₀ > 1`, `R₀ = 1`, `R₀ < 1`.
* `eulerLotka_root_lt_iff`: comparison of two schedules. The root of `m'` exceeds that of `m`
  iff `m'` discounted at `m`'s own growth rate exceeds one.
* `eulerLotka_root_eq_of_eq_on_support`: two schedules with the same reproductive ages and
  values have the same root (used for post-reproductive survival in `Grandmother`).

The existence proof is by the intermediate value theorem on an explicit interval; no limits
at infinity are needed.
-/

namespace Anthro.LifeHistory.EulerLotka

open Finset Real

noncomputable section

variable {n : ℕ}

/-- DEFINITION. Left-hand side of the discrete Euler–Lotka equation for schedule `m`
at growth rate `r`; age of index `x` is `x + 1`. -/
def lotka (m : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ x : Fin n, m x * exp (-(r * ((x : ℝ) + 1)))

/-- DEFINITION. Net reproductive rate `R₀ = ∑ₓ m x`. -/
def netReproductiveRate (m : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, m x

/-- DEFINITION. The schedule is admissible: non-negative with positive total. -/
structure Admissible (m : Fin n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  total_pos : 0 < netReproductiveRate m

/-- Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_zero` in the upstream package `whole`. -/
lemma lotka_zero (m : Fin n → ℝ) : lotka m 0 = netReproductiveRate m :=
  Unification.Spine.LeslieMatrix.charSum_zero m

lemma Admissible.exists_pos {m : Fin n → ℝ} (h : Admissible m) : ∃ x, 0 < m x :=
  Unification.Spine.LeslieMatrix.AdmissibleWeights.exists_pos ⟨h.nonneg, h.total_pos⟩

lemma continuous_lotka (m : Fin n → ℝ) : Continuous (lotka m) :=
  Unification.Spine.LeslieMatrix.continuous_charSum m

/-- PROVED. The Euler–Lotka function is strictly decreasing in `r`.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_strictAnti` in the upstream package `whole`. -/
theorem lotka_strictAnti {m : Fin n → ℝ} (h : Admissible m) : StrictAnti (lotka m) :=
  Unification.Spine.LeslieMatrix.charSum_strictAnti ⟨h.nonneg, h.total_pos⟩

/-- PROVED (BRIDGE: Euler–Lotka). A non-negative finite maternity schedule with positive total
has exactly one real growth rate `r` solving `∑ₓ m x · exp (-r (x+1)) = 1`.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_existsUnique` in the upstream package `whole`. -/
theorem eulerLotka_existsUnique {m : Fin n → ℝ} (h : Admissible m) :
    ∃! r : ℝ, lotka m r = 1 :=
  Unification.Spine.LeslieMatrix.charSum_existsUnique ⟨h.nonneg, h.total_pos⟩

/-- PROVED. The Euler–Lotka root is positive iff the net reproductive rate exceeds one.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_root_pos_iff` in the upstream package `whole`. -/
theorem eulerLotka_root_pos_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : 0 < r ↔ 1 < netReproductiveRate m :=
  Unification.Spine.LeslieMatrix.charSum_root_pos_iff ⟨h.nonneg, h.total_pos⟩ hr

/-- PROVED. The Euler–Lotka root is zero iff the net reproductive rate is one.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_root_zero_iff` in the upstream package `whole`. -/
theorem eulerLotka_root_zero_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : r = 0 ↔ netReproductiveRate m = 1 :=
  Unification.Spine.LeslieMatrix.charSum_root_zero_iff ⟨h.nonneg, h.total_pos⟩ hr

/-- PROVED. The Euler–Lotka root is negative iff the net reproductive rate is below one.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_root_neg_iff` in the upstream package `whole`. -/
theorem eulerLotka_root_neg_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : r < 0 ↔ netReproductiveRate m < 1 :=
  Unification.Spine.LeslieMatrix.charSum_root_neg_iff ⟨h.nonneg, h.total_pos⟩ hr

/-- PROVED. Comparison of two admissible schedules `m, m'` with Euler–Lotka roots `r, r'`:
`r < r'` iff the new schedule, discounted at the old growth rate, exceeds one; equivalently
iff `∑ₓ (m' x - m x) e^{-r(x+1)} > 0`.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_root_lt_iff` in the upstream package `whole`. -/
theorem eulerLotka_root_lt_iff {m m' : Fin n → ℝ} (h' : Admissible m')
    {r r' : ℝ} (hr : lotka m r = 1) (hr' : lotka m' r' = 1) :
    r < r' ↔ 0 < ∑ x : Fin n, (m' x - m x) * exp (-(r * ((x : ℝ) + 1))) :=
  Unification.Spine.LeslieMatrix.charSum_root_lt_iff ⟨h'.nonneg, h'.total_pos⟩ hr hr'

/-- PROVED. Two admissible schedules that agree at every age have the same Euler–Lotka root.
Stated with an explicit support condition so that it applies to survivorship changes at ages
with zero fecundity: if `m x = l x * b x` and `m' x = l' x * b x`, and `l, l'` agree wherever
`b x ≠ 0`, the roots coincide.
Proof: the general lemma `Unification.Spine.LeslieMatrix.charSum_root_eq_of_eq_on_support` in the upstream package `whole`. -/
theorem eulerLotka_root_eq_of_eq_on_support {l l' b : Fin n → ℝ}
    (hl : ∀ x, b x ≠ 0 → l x = l' x)
    {r r' : ℝ} (h' : Admissible (fun x => l' x * b x))
    (hr : lotka (fun x => l x * b x) r = 1) (hr' : lotka (fun x => l' x * b x) r' = 1) :
    r = r' :=
  Unification.Spine.LeslieMatrix.charSum_root_eq_of_eq_on_support
    hl ⟨h'.nonneg, h'.total_pos⟩ hr hr'

end

end Anthro.LifeHistory.EulerLotka
