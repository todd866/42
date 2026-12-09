/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Unification.Spine.AffineRecursion

/-!
# A cumulative code with loss: how many teachers keep it alive

A stylised exact model of the cultural ratchet in the spirit of Tomasello (1999, *The Cultural
Origins of Human Cognition* [verify]) and Henrich (2004 [verify]).

## Model (DEFINITION)

A code has `K` components. Each component is held or lost independently. A learner has `n`
teachers; each teacher passes a held component on with probability `s ∈ (0, 1)`, so a held
component is retained into the next generation with probability

  `ρ(n) = 1 - (1 - s)^n`  (at least one teacher succeeds).

**Model A (independent re-invention).** A lost component is re-invented with probability
`μ ∈ (0, 1]` per generation. The probability `p_t` that a component is held follows
`p_{t+1} = ρ p_t + μ (1 - p_t)`, and the expected repertoire is `K p_t`.

**Model B (cumulative building).** New components are built on held ones: the expected
repertoire follows `x_{t+1} = (ρ(n) + λ) x_t` with building rate `λ ∈ (0, 1)`, below any upper
limit on the repertoire.

## Main results (PROVED unless marked)

* `stationary_fixed`; `stationary_eq` (ILLUSTRATION, algebra): Model A's stationary holding
  probability is `p* = μ/(1 - ρ + μ)`; with `n` teachers the stationary expected repertoire is
  `K μ / (μ + (1 - s)^n)`.
* `holding_tendsto`: from any start, `p_t → p*` when `|ρ - μ| < 1`.
* `retention_strictMono`, `repertoire_strictMono`: retention and the stationary repertoire rise
  strictly with the number of teachers.
* `no_invention_collapse`: in Model A without re-invention (`μ = 0`) and `ρ < 1`, the
  repertoire tends to `0` for any number of teachers. With re-invention (`μ > 0`) and
  `|ρ - μ| < 1`, Model A tends to `p* > 0` instead (`holding_tendsto`).
* `cumulative_collapse_iff`: in Model B, a positive repertoire tends to `0` iff
  `ρ(n) + λ < 1`, iff `λ < (1 - s)^n` (`threshold_iff`, ILLUSTRATION), iff `n < log λ / log (1 - s)`
  (`threshold_n_iff`). `cumulative_grows`: if `ρ(n) + λ > 1` a positive repertoire grows without bound. At
  `ρ(n) + λ = 1` it stays at its start.
-/

namespace Anthro.Culture.Ratchet

open Filter Topology Real

noncomputable section

/-- DEFINITION. Retention with `n` teachers, each succeeding with probability `s`. -/
def retention (s : ℝ) (n : ℕ) : ℝ := 1 - (1 - s) ^ n

/-- DEFINITION. Model A's update of the holding probability. -/
def stepA (ρ μ p : ℝ) : ℝ := ρ * p + μ * (1 - p)

/-- DEFINITION. Model A's trajectory. -/
def trajA (ρ μ p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | t + 1 => stepA ρ μ (trajA ρ μ p₀ t)

/-- DEFINITION. Stationary holding probability `μ/(1 - ρ + μ)`. -/
def pstar (ρ μ : ℝ) : ℝ := μ / (1 - ρ + μ)

private lemma stepA_eq_affineStep (ρ μ : ℝ) :
    stepA ρ μ = Unification.Spine.AffineRecursion.affineStep (ρ - μ) μ := by
  funext p
  unfold stepA Unification.Spine.AffineRecursion.affineStep
  ring

private lemma pstar_eq_affineFixed (ρ μ : ℝ) :
    pstar ρ μ = Unification.Spine.AffineRecursion.affineFixed (ρ - μ) μ := by
  unfold pstar Unification.Spine.AffineRecursion.affineFixed
  congr 1
  ring

private lemma trajA_eq_iterate (ρ μ p₀ : ℝ) (t : ℕ) :
    trajA ρ μ p₀ t = (Unification.Spine.AffineRecursion.affineStep (ρ - μ) μ)^[t] p₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trajA, Function.iterate_succ_apply', ih, stepA_eq_affineStep]

/-- PROVED. `p*` is a fixed point of Model A (when `1 - ρ + μ ≠ 0`).
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_fixed` in the upstream package `whole`. -/
theorem stationary_fixed {ρ μ : ℝ} (h : 1 - ρ + μ ≠ 0) : stepA ρ μ (pstar ρ μ) = pstar ρ μ := by
  rw [stepA_eq_affineStep, pstar_eq_affineFixed]
  exact Unification.Spine.AffineRecursion.affineStep_fixed (by intro h'; apply h; linarith) μ

/-- ILLUSTRATION (algebra). With `n` teachers the stationary expected repertoire is
`K μ / (μ + (1 - s)^n)`. -/
theorem stationary_eq (K s μ : ℝ) (n : ℕ) :
    K * pstar (retention s n) μ = K * μ / (μ + (1 - s) ^ n) := by
  unfold pstar retention
  rw [mul_div_assoc]
  congr 2
  ring

/-- PROVED. Model A in closed form: `p_t - p* = (ρ - μ)^t (p₀ - p*)`.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_iterate_sub_fixed` in the upstream package `whole`. -/
theorem trajA_eq {ρ μ : ℝ} (h : 1 - ρ + μ ≠ 0) (p₀ : ℝ) (t : ℕ) :
    trajA ρ μ p₀ t - pstar ρ μ = (ρ - μ) ^ t * (p₀ - pstar ρ μ) := by
  rw [trajA_eq_iterate, pstar_eq_affineFixed]
  exact Unification.Spine.AffineRecursion.affineStep_iterate_sub_fixed
    (by intro h'; apply h; linarith) μ p₀ t

/-- PROVED. If `|ρ - μ| < 1`, the holding probability converges to `p*` from any start.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_tendsto` in the upstream package `whole`. -/
theorem holding_tendsto {ρ μ : ℝ} (h : 1 - ρ + μ ≠ 0) (hc : |ρ - μ| < 1) (p₀ : ℝ) :
    Tendsto (trajA ρ μ p₀) atTop (𝓝 (pstar ρ μ)) := by
  have heq : trajA ρ μ p₀ =
      fun t => (Unification.Spine.AffineRecursion.affineStep (ρ - μ) μ)^[t] p₀ :=
    funext (trajA_eq_iterate ρ μ p₀)
  rw [heq, pstar_eq_affineFixed]
  exact Unification.Spine.AffineRecursion.affineStep_tendsto hc μ p₀

/-- PROVED. Retention rises strictly with the number of teachers (`0 < s < 1`). -/
theorem retention_strictMono {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    StrictMono (retention s) := by
  intro a b hab
  unfold retention
  have : (1 - s) ^ b < (1 - s) ^ a := pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hab
  linarith

/-- PROVED. The stationary expected repertoire rises strictly with the number of teachers
(`0 < s < 1`, `μ > 0`, `K > 0`). -/
theorem repertoire_strictMono {K s μ : ℝ} (hK : 0 < K) (hs0 : 0 < s) (hs1 : s < 1)
    (hμ : 0 < μ) : StrictMono fun n : ℕ => K * pstar (retention s n) μ := by
  intro a b hab
  simp only [stationary_eq]
  have hb : (1 - s) ^ b < (1 - s) ^ a := pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hab
  have hb0 : 0 < (1 - s) ^ b := pow_pos (by linarith) b
  exact div_lt_div_of_pos_left (mul_pos hK hμ) (by linarith) (by linarith)

/-- PROVED. Without re-invention (`μ = 0`) and with `0 ≤ ρ < 1`, Model A collapses to `0`. -/
theorem no_invention_collapse {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p₀ : ℝ) :
    Tendsto (trajA ρ 0 p₀) atTop (𝓝 0) := by
  have h : (1 : ℝ) - ρ + 0 ≠ 0 := by linarith
  have := holding_tendsto h (by rw [abs_lt]; constructor <;> linarith) p₀
  simpa [pstar] using this

/-- DEFINITION. Model B's expected repertoire after `t` generations. -/
def trajB (a x₀ : ℝ) (t : ℕ) : ℝ := a ^ t * x₀

/-- PROVED. In Model B with growth factor `a = ρ(n) + λ ≥ 0`, a positive repertoire tends to
`0` iff `a < 1`. -/
theorem cumulative_collapse_iff {a x₀ : ℝ} (ha : 0 ≤ a) (hx : 0 < x₀) :
    Tendsto (trajB a x₀) atTop (𝓝 0) ↔ a < 1 := by
  unfold trajB
  constructor
  · intro h
    have h2 : Tendsto (fun t : ℕ => a ^ t) atTop (𝓝 0) := by
      have := h.mul_const x₀⁻¹
      simpa [mul_assoc, mul_inv_cancel₀ hx.ne'] using this
    have := tendsto_pow_atTop_nhds_zero_iff.mp h2
    rwa [abs_of_nonneg ha] at this
  · intro h
    have := (tendsto_pow_atTop_nhds_zero_iff.mpr (by rwa [abs_of_nonneg ha])).mul_const x₀
    simpa using this

/-- PROVED. In Model B, if `a > 1` a positive repertoire grows without bound. -/
theorem cumulative_grows {a x₀ : ℝ} (ha : 1 < a) (hx : 0 < x₀) :
    Tendsto (trajB a x₀) atTop atTop := by
  unfold trajB
  exact (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const hx

/-- ILLUSTRATION (rearrangement). The threshold in terms of teaching: `ρ(n) + λ < 1` iff
`λ < (1 - s)^n`. -/
theorem threshold_iff (s l : ℝ) (n : ℕ) : retention s n + l < 1 ↔ l < (1 - s) ^ n := by
  unfold retention; constructor <;> intro h <;> linarith

/-- PROVED. For `0 < s < 1` and `λ > 0`: `λ < (1 - s)^n` iff `n < log λ / log (1 - s)`. -/
theorem threshold_n_iff {s l : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hl0 : 0 < l) (n : ℕ) :
    l < (1 - s) ^ n ↔ (n : ℝ) < log l / log (1 - s) := by
  have h1 : 0 < 1 - s := by linarith
  have hlog : log (1 - s) < 0 := log_neg h1 (by linarith)
  rw [lt_div_iff_of_neg hlog, ← log_lt_log_iff hl0 (pow_pos h1 n), log_pow]

end

end Anthro.Culture.Ratchet
