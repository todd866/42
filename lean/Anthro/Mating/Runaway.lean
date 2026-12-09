/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fisherian runaway, linearised

Classical sources: Fisher (1930, *The Genetical Theory of Natural Selection*); Lande (1981,
*Models of speciation by sexual selection on polygenic traits*, PNAS 78, 3721–3725 [verify]);
Kirkpatrick (1982, *Sexual selection and the evolution of female choice*, Evolution 36, 1–12
[verify]). Human societies only.

## Model

`z` is the mean of a display trait in one sex and `p` the mean preference for it in the other
sex. The net selection on the trait is `s = a·p - c·z`: sexual selection of strength `a > 0`
from the preference, natural selection of strength `c > 0` toward the optimum `0`. The trait
responds with additive variance `G > 0`; the preference is under no direct selection and
responds only through the genetic covariance `B` between trait and preference. One generation:

  `z' = z + G·s`,  `p' = p + B·s`.

## Main results

* `equilibrium_iff` (BRIDGE, Lande 1981): `(z, p)` is fixed iff `p = (c/a)·z`, a line of equilibria.
* `s_step`, `s_iter` (PROVED): `s' = (1 + aB - cG)·s`, so `s_t = (1 + aB - cG)^t · s_0`.
* `trajectory_line` (PROVED): every trajectory moves on a straight line of slope `B/G`.
* `runaway_iff` (BRIDGE, Lande 1981): if `s_0 ≠ 0`, `B ≥ 0` and `cG < 2`, the distance from the
  line of equilibria grows without bound iff `B/G > c/a`, the genetic regression of preference
  on trait exceeds the slope of the line of equilibria.
* `approach_iff` (BRIDGE): under the same conditions, the population returns to the line iff
  `B/G < c/a`.
* `neutral_at_boundary` (PROVED): at `aB = cG` the distance never changes.
* `runaway_traits` (PROVED): runaway of `s` forces the trait or the preference to diverge.
-/

namespace Anthro.Mating.Runaway

open Filter Topology

/-- DEFINITION. Net selection on the trait. -/
def sel (a c z p : ℝ) : ℝ := a * p - c * z

/-- DEFINITION. One generation of the linearised model, as a map on `(z, p)`. -/
def step (a c G B : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 + G * sel a c v.1 v.2, v.2 + B * sel a c v.1 v.2)

/-- DEFINITION. The state after `t` generations. -/
def traj (a c G B : ℝ) (v : ℝ × ℝ) (t : ℕ) : ℝ × ℝ := (step a c G B)^[t] v

/-- BRIDGE (Lande 1981). A state is an equilibrium iff it lies on the line `p = (c/a)·z`. -/
theorem equilibrium_iff {a c G B : ℝ} (ha : 0 < a) (hG : 0 < G) (v : ℝ × ℝ) :
    step a c G B v = v ↔ v.2 = c / a * v.1 := by
  obtain ⟨z, p⟩ := v
  simp only [step, sel, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -⟩
    have : G * (a * p - c * z) = 0 := by linarith
    have h0 : a * p - c * z = 0 := (mul_eq_zero.mp this).resolve_left hG.ne'
    field_simp; linarith
  · intro h
    have h0 : a * p - c * z = 0 := by rw [h]; field_simp; ring
    rw [h0]; simp

/-- PROVED. Selection after one generation: `s' = (1 + aB - cG)·s`. -/
theorem s_step (a c G B : ℝ) (v : ℝ × ℝ) :
    sel a c (step a c G B v).1 (step a c G B v).2 =
      (1 + a * B - c * G) * sel a c v.1 v.2 := by
  simp only [step, sel]; ring

/-- PROVED. `s_t = (1 + aB - cG)^t · s_0`. -/
theorem s_iter (a c G B : ℝ) (v : ℝ × ℝ) (t : ℕ) :
    sel a c (traj a c G B v t).1 (traj a c G B v t).2 =
      (1 + a * B - c * G) ^ t * sel a c v.1 v.2 := by
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    have : traj a c G B v (t + 1) = step a c G B (traj a c G B v t) := by
      simp only [traj]; rw [Function.iterate_succ_apply']
    rw [this, s_step, ih, pow_succ]; ring

/-- PROVED. Trajectories are straight lines of slope `B/G`:
`B·(z_t - z_0) = G·(p_t - p_0)`. -/
theorem trajectory_line (a c G B : ℝ) (v : ℝ × ℝ) (t : ℕ) :
    B * ((traj a c G B v t).1 - v.1) = G * ((traj a c G B v t).2 - v.2) := by
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    have : traj a c G B v (t + 1) = step a c G B (traj a c G B v t) := by
      simp only [traj]; rw [Function.iterate_succ_apply']
    rw [this]; simp only [step]; linarith

/-- PROVED (helper). The runaway comparison in product form. -/
lemma ratio_iff {a c G B : ℝ} (ha : 0 < a) (hG : 0 < G) :
    c / a < B / G ↔ 0 < a * B - c * G := by
  rw [div_lt_div_iff₀ ha hG]; constructor <;> intro h <;> linarith

/-- BRIDGE (Lande 1981). Runaway: the distance from the line of equilibria grows without bound
iff the genetic regression `B/G` of preference on trait exceeds the slope `c/a` of the line. -/
theorem runaway_iff {a c G B : ℝ} (ha : 0 < a) (hG : 0 < G) (hB : 0 ≤ B) (hcG : c * G < 2)
    (v : ℝ × ℝ) (hs : sel a c v.1 v.2 ≠ 0) :
    Tendsto (fun t => |sel a c (traj a c G B v t).1 (traj a c G B v t).2|) atTop atTop ↔
      c / a < B / G := by
  rw [ratio_iff ha hG]
  simp only [s_iter, abs_mul, abs_pow]
  have hs0 : 0 < |sel a c v.1 v.2| := abs_pos.mpr hs
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hb : |1 + a * B - c * G| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg ha.le hB]
    have hbd : ∀ t : ℕ, |1 + a * B - c * G| ^ t * |sel a c v.1 v.2| ≤ |sel a c v.1 v.2| :=
      fun t => mul_le_of_le_one_left hs0.le (pow_le_one₀ (abs_nonneg _) hb)
    obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop |sel a c v.1 v.2|)).exists
    exact absurd (hbd t) (not_le.mpr ht)
  · intro h
    have h1 : 1 < |1 + a * B - c * G| := by
      rw [abs_of_pos (by linarith)]; linarith
    exact (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const hs0

/-- BRIDGE. Return to the line: the distance tends to zero iff `B/G < c/a`. -/
theorem approach_iff {a c G B : ℝ} (ha : 0 < a) (hG : 0 < G) (hB : 0 ≤ B) (hcG : c * G < 2)
    (v : ℝ × ℝ) (hs : sel a c v.1 v.2 ≠ 0) :
    Tendsto (fun t => sel a c (traj a c G B v t).1 (traj a c G B v t).2) atTop (𝓝 0) ↔
      B / G < c / a := by
  have hr : B / G < c / a ↔ a * B - c * G < 0 := by
    rw [div_lt_div_iff₀ hG ha]; constructor <;> intro h <;> linarith
  rw [hr]
  simp only [s_iter]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : 1 ≤ 1 + a * B - c * G := by linarith
    have hn : Tendsto (fun t : ℕ => |(1 + a * B - c * G) ^ t * sel a c v.1 v.2|) atTop
        (𝓝 0) := by simpa using h.abs
    have hge : ∀ t : ℕ, |sel a c v.1 v.2| ≤ |(1 + a * B - c * G) ^ t * sel a c v.1 v.2| := by
      intro t; rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ h1)
    have := ge_of_tendsto hn (Eventually.of_forall hge)
    exact absurd (abs_pos.mpr hs) (not_lt.mpr this)
  · intro h
    have hb : |1 + a * B - c * G| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [mul_nonneg ha.le hB]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).mul_const (sel a c v.1 v.2)

/-- PROVED. On the boundary `aB = cG` the distance from the line of equilibria never changes. -/
theorem neutral_at_boundary {a c G B : ℝ} (h : a * B = c * G) (v : ℝ × ℝ) (t : ℕ) :
    sel a c (traj a c G B v t).1 (traj a c G B v t).2 = sel a c v.1 v.2 := by
  rw [s_iter, show 1 + a * B - c * G = 1 by linarith, one_pow, one_mul]

/-- PROVED. If the selection `s` diverges, so does the trait or the preference:
`abs s ≤ a·abs p + c·abs z`. -/
theorem runaway_traits {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (w : ℕ → ℝ × ℝ)
    (h : Tendsto (fun t => |sel a c (w t).1 (w t).2|) atTop atTop) :
    Tendsto (fun t => a * |(w t).2| + c * |(w t).1|) atTop atTop := by
  refine tendsto_atTop_mono (fun t => ?_) h
  unfold sel
  calc |a * (w t).2 - c * (w t).1| ≤ |a * (w t).2| + |c * (w t).1| := abs_sub _ _
    _ = a * |(w t).2| + c * |(w t).1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hc]

end Anthro.Mating.Runaway
