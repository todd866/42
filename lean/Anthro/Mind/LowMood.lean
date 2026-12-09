/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv

/-!
# Low mood as a regulator of effort, stylised

Nesse (2000, *Is depression an adaptation?*, Archives of General Psychiatry 57, 14–20
[verify]); Klinger (1975, *Consequences of commitment to and disengagement from incentives*,
Psychological Review 82, 1–25 [verify]).

## Model (DEFINITION)

A person chooses effort `e ≥ 0` toward a goal of value `V ≥ 0`. Success has probability `q(e)`,
concave in effort, with `q(0) = 0` when no effort is spent, and slope `q′(0)` at zero effort.
Effort costs `k > 0` per unit. The payoff of effort `e` is `U(e) = V q(e) − k e`. An outside
option (doing something else) is worth `O ≥ 0`.

A downward update of the prospects multiplies the success function by `θ ≥ 0` (below 1 for a downgrade): after it,
success has probability `θ q(e)`.

## Main results

* `effort_zero_optimal` (PROVED): if `V q′(0) ≤ k`, zero effort is optimal: `U(e) ≤ U(0)` for
  every `e ≥ 0`.
* `effort_zero_strict` (PROVED): if `V q′(0) < k`, every positive effort is strictly worse.
* `disengage_after_update` (PROVED): after an update with `θ V q′(0) ≤ k`, no effort on the goal
  beats the outside option: `θ V q(e) − k e ≤ O` for every `e ≥ 0`.
* `update_threshold_iff` (ILLUSTRATION): for `V q′(0) > 0`, the update triggers that condition
  iff `θ ≤ k / (V q′(0))`.

THESIS (not proved): that low mood is, in part, the felt form of this regulator: withdrawing
effort from a goal whose prospects have been revised downward.
-/

namespace Anthro.Mind.LowMood

open Set

/-- DEFINITION. Payoff of effort `e`. -/
def U (V k : ℝ) (q : ℝ → ℝ) (e : ℝ) : ℝ := V * q e - k * e

/-- PROVED (helper). Tangent bound at zero for a concave success function:
`q(e) ≤ q(0) + q′(0) e` for `e > 0`. -/
lemma tangent_bound {q : ℝ → ℝ} {d : ℝ} (hq : ConcaveOn ℝ (Ici 0) q) (hd : HasDerivAt q d 0)
    {e : ℝ} (he : 0 < e) : q e ≤ q 0 + d * e := by
  have := hq.slope_le_of_hasDerivAt (mem_Ici.mpr le_rfl) (mem_Ici.mpr he.le) he hd
  rw [slope_def_field, div_le_iff₀ (by linarith)] at this
  linarith

/-- PROVED. If `V q′(0) ≤ k`, zero effort is optimal. -/
theorem effort_zero_optimal {V k d : ℝ} {q : ℝ → ℝ} (hV : 0 ≤ V)
    (hq : ConcaveOn ℝ (Ici 0) q) (hd : HasDerivAt q d 0) (hmc : V * d ≤ k) {e : ℝ}
    (he : 0 ≤ e) : U V k q e ≤ U V k q 0 := by
  rcases he.eq_or_lt with h | h
  · rw [← h]
  · have := mul_le_mul_of_nonneg_left (tangent_bound hq hd h) hV
    unfold U
    nlinarith

/-- PROVED. If `V q′(0) < k`, every positive effort is strictly worse than none. -/
theorem effort_zero_strict {V k d : ℝ} {q : ℝ → ℝ} (hV : 0 ≤ V)
    (hq : ConcaveOn ℝ (Ici 0) q) (hd : HasDerivAt q d 0) (hmc : V * d < k) {e : ℝ}
    (he : 0 < e) : U V k q e < U V k q 0 := by
  have := mul_le_mul_of_nonneg_left (tangent_bound hq hd he) hV
  unfold U
  nlinarith

/-- PROVED. Disengagement: if `q(0) = 0`, the outside option is worth `O ≥ 0`, and after the
update `θ V q′(0) ≤ k` (`θ ≥ 0`), then no effort on the goal beats the outside option. -/
theorem disengage_after_update {V k d θ O : ℝ} {q : ℝ → ℝ} (hV : 0 ≤ V) (hθ : 0 ≤ θ)
    (hq : ConcaveOn ℝ (Ici 0) q) (hd : HasDerivAt q d 0) (hq0 : q 0 = 0) (hO : 0 ≤ O)
    (hupd : θ * V * d ≤ k) {e : ℝ} (he : 0 ≤ e) : θ * V * q e - k * e ≤ O := by
  have hq' : ConcaveOn ℝ (Ici 0) (fun x => θ * q x) := by
    simpa [smul_eq_mul] using hq.smul hθ
  have hd' : HasDerivAt (fun x => θ * q x) (θ * d) 0 := hd.const_mul θ
  have := effort_zero_optimal (k := k) hV hq' hd' (by linarith) he
  unfold U at this
  simp only [hq0, mul_zero, sub_zero] at this
  nlinarith

/-- ILLUSTRATION (rearrangement). For `V q′(0) > 0`, the post-update condition
`θ V q′(0) ≤ k` holds iff `θ ≤ k/(V q′(0))`. -/
theorem update_threshold_iff {V k d θ : ℝ} (h : 0 < V * d) :
    θ * V * d ≤ k ↔ θ ≤ k / (V * d) := by
  rw [le_div_iff₀ h, mul_assoc]

end Anthro.Mind.LowMood
