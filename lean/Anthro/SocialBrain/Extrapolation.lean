/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Mating.Bateman
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Ordinary least squares prediction intervals and log-scale back-transformation

This module formalises the regression-extrapolation mechanics used to derive group-size
predictions from log–log comparative regressions (Dunbar 1992, *Journal of Human Evolution*
22:469–493; Dunbar 1993, *Behavioral and Brain Sciences* 16:681–694; Lindenfors, Wartel & Lind
2021, *Biology Letters* 17:20210158).

It reuses the finite-sample regression definitions (`mean`, `dev`, `S`, `grad`, `resid`,
`var_decomp`) from `Anthro.Mating.Bateman`.

## Main results

* `ols_pythagorean`, `ols_minimises_sse` (BRIDGE / PROVED): the OLS intercept and slope
  uniquely minimise the sum of squared residuals over all lines `a + b x`.
* `predWeight_sum`, `predWeight_linear`, `olsPredict_eq_weighted_sum`, `predWeight_sq_sum`,
  `pred_error_var_factor` (PROVED): the point prediction at `x₀` is a linear
  combination `∑ w_i(x₀) y_i` with `∑ w_i = 1`, `∑ w_i x_i = x₀`, and exact sum of squared
  weights `∑ w_i(x₀)² = 1/n + (x₀ - x̄)² / S_xx`, yielding the prediction variance factor
  `1 + 1/n + (x₀ - x̄)² / S_xx`.
* `predVar_strictMono_sq_dist`, `predHalfWidth_strictMono_sq_dist`, `predHalfWidth_min_at_mean`
  (PROVED): the prediction-interval half-width grows strictly with `(x₀ - x̄)²` and is
  uniquely minimised at `x₀ = x̄`.
* `predHalfWidth_gt_meanHalfWidth`, `predHalfWidth_gt_irreducible` (PROVED): the prediction
  interval strictly exceeds the confidence interval for the conditional mean and has an
  irreducible floor `t · s`.
* `backtransform_multiplicative`, `backtransform_asymmetric`,
  `backtransform_upper_arm_gt_lower_arm`, `backtransform_midpoint_gt_point` (PROVED):
  back-transforming a symmetric log-scale interval `[ŷ - w, ŷ + w]` with base `b > 1` yields a
  multiplicative interval `[b^ŷ / b^w, b^ŷ · b^w]` whose upper arm strictly exceeds its lower
  arm on the original scale whenever `w > 0`.
* `golden_ols_check` (ILLUSTRATION): exact rational evaluation checked against the Rust crate
  `rust/social-brain`.
-/

namespace Unification.Anthro.SocialBrain.Extrapolation

open Finset Anthro.Mating.Bateman

noncomputable section

variable {ι : Type*}

/-- DEFINITION. OLS intercept `ȳ - β̂ x̄`. -/
def olsIntercept (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  mean s y - grad s x y * mean s x

/-- DEFINITION. OLS point prediction at query value `x₀`. -/
def olsPredict (s : Finset ι) (x y : ι → ℝ) (x₀ : ℝ) : ℝ :=
  olsIntercept s x y + grad s x y * x₀

/-- DEFINITION. Residual sum of squares `SSE = ∑ e_i²`. -/
def sse (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, resid s x y i ^ 2

/-- DEFINITION. Unbiased residual variance estimate `s² = SSE / (n - 2)`. -/
def residVar (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  sse s x y / ((s.card : ℝ) - 2)

/-- DEFINITION. Linear-estimator weight `w_i(x₀) = 1/n + (x₀ - x̄)(x_i - x̄)/S_xx`. -/
def predWeight (s : Finset ι) (x : ι → ℝ) (x₀ : ℝ) (i : ι) : ℝ :=
  1 / (s.card : ℝ) + (x₀ - mean s x) * dev s x i / S s x x

/-- DEFINITION. Leverage `h(x₀) = 1/n + (x₀ - x̄)² / S_xx`. -/
def leverage (s : Finset ι) (x : ι → ℝ) (x₀ : ℝ) : ℝ :=
  1 / (s.card : ℝ) + (x₀ - mean s x) ^ 2 / S s x x

/-- DEFINITION. Prediction variance multiplier `1 + 1/n + (x₀ - x̄)² / S_xx`. -/
def predVarFactor (s : Finset ι) (x : ι → ℝ) (x₀ : ℝ) : ℝ :=
  1 + leverage s x x₀

/-- DEFINITION. Variance of the estimated conditional mean at `x₀`: `s² · h(x₀)`. -/
def meanVar (s : Finset ι) (x y : ι → ℝ) (x₀ : ℝ) : ℝ :=
  residVar s x y * leverage s x x₀

/-- DEFINITION. Variance of a new prediction error at `x₀`: `s² · (1 + h(x₀))`. -/
def predVar (s : Finset ι) (x y : ι → ℝ) (x₀ : ℝ) : ℝ :=
  residVar s x y * predVarFactor s x x₀

/-- DEFINITION. Confidence-interval half-width for the conditional mean at `x₀`. -/
def meanHalfWidth (s : Finset ι) (x y : ι → ℝ) (x₀ t : ℝ) : ℝ :=
  t * Real.sqrt (meanVar s x y x₀)

/-- DEFINITION. Prediction-interval half-width for a new observation at `x₀`. -/
def predHalfWidth (s : Finset ι) (x y : ι → ℝ) (x₀ t : ℝ) : ℝ :=
  t * Real.sqrt (predVar s x y x₀)

/-- DEFINITION. Back-transformed point estimate `b^ŷ`. -/
def backtransformPoint (b yhat : ℝ) : ℝ := b ^ yhat

/-- DEFINITION. Back-transformed lower endpoint `b^(ŷ - w)`. -/
def backtransformLower (b yhat w : ℝ) : ℝ := b ^ (yhat - w)

/-- DEFINITION. Back-transformed upper endpoint `b^(ŷ + w)`. -/
def backtransformUpper (b yhat w : ℝ) : ℝ := b ^ (yhat + w)

/-- PROVED (helper). Sample deviations sum to zero on any nonempty finite set. -/
lemma sum_dev_eq_zero {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    ∑ i ∈ s, dev s x i = 0 := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold dev mean
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- PROVED (helper). Sample residuals sum to zero on any nonempty finite set. -/
lemma sum_resid_eq_zero {s : Finset ι} (hs : s.Nonempty) (x y : ι → ℝ) :
    ∑ i ∈ s, resid s x y i = 0 := by
  unfold resid
  rw [sum_sub_distrib, ← mul_sum, sum_dev_eq_zero hs y, sum_dev_eq_zero hs x]
  ring

/-- PROVED (helper). The OLS residual equals `y_i - (α̂ + β̂ x_i)`. -/
lemma ols_resid_eq (s : Finset ι) (x y : ι → ℝ) (i : ι) :
    y i - (olsIntercept s x y + grad s x y * x i) = resid s x y i := by
  unfold olsIntercept resid dev
  ring

/-- BRIDGE. Exact OLS Pythagorean decomposition: for any line `a + b x`, the sum of squared
errors splits into `SSE` plus the intercept-shift penalty and the slope-deviation penalty. -/
theorem ols_pythagorean {s : Finset ι} (hs : s.Nonempty) (x y : ι → ℝ) (hS : S s x x ≠ 0)
    (a b : ℝ) :
    ∑ i ∈ s, (y i - (a + b * x i)) ^ 2 =
      sse s x y +
      (s.card : ℝ) * (mean s y - (a + b * mean s x)) ^ 2 +
      (b - grad s x y) ^ 2 * S s x x := by
  set c := mean s y - (a + b * mean s x)
  set d := grad s x y - b
  have hrew : ∀ i, y i - (a + b * x i) = resid s x y i + c + d * dev s x i := by
    intro i
    simp only [c, d, resid, dev]
    ring
  have hsum : ∑ i ∈ s, (y i - (a + b * x i)) ^ 2 =
      ∑ i ∈ s, (resid s x y i ^ 2 + c ^ 2 + d ^ 2 * (dev s x i * dev s x i)
        + 2 * c * resid s x y i + 2 * d * (dev s x i * resid s x y i)
        + 2 * c * d * dev s x i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [hrew i]
    ring
  rw [hsum]
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have h1 : ∑ i ∈ s, resid s x y i = 0 := sum_resid_eq_zero hs x y
  have h2 : ∑ i ∈ s, dev s x i * resid s x y i = 0 := (var_decomp s x y hS).2
  have h3 : ∑ i ∈ s, dev s x i = 0 := sum_dev_eq_zero hs x
  rw [h1, h2, h3]
  unfold sse S
  simp only [c, d]
  ring

/-- PROVED. The OLS intercept and slope minimise the sum of squared errors over all lines,
and when `0 < S_xx` the minimiser is unique. -/
theorem ols_minimises_sse {s : Finset ι} (hs : s.Nonempty) (x y : ι → ℝ) (hS : 0 < S s x x)
    (a b : ℝ) :
    sse s x y ≤ ∑ i ∈ s, (y i - (a + b * x i)) ^ 2 ∧
      (∑ i ∈ s, (y i - (a + b * x i)) ^ 2 = sse s x y ↔
        a = olsIntercept s x y ∧ b = grad s x y) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [ols_pythagorean hs x y hS.ne' a b]
  have hterm1 : 0 ≤ (s.card : ℝ) * (mean s y - (a + b * mean s x)) ^ 2 := by positivity
  have hterm2 : 0 ≤ (b - grad s x y) ^ 2 * S s x x := by positivity
  constructor
  · linarith
  · constructor
    · intro heq
      have hsum0 : (s.card : ℝ) * (mean s y - (a + b * mean s x)) ^ 2 +
          (b - grad s x y) ^ 2 * S s x x = 0 := by linarith
      have ht1 : (s.card : ℝ) * (mean s y - (a + b * mean s x)) ^ 2 = 0 := by linarith
      have ht2 : (b - grad s x y) ^ 2 * S s x x = 0 := by linarith
      have hb : b = grad s x y := by
        have hsq : (b - grad s x y) ^ 2 = 0 := (mul_eq_zero.mp ht2).resolve_right hS.ne'
        linarith [sq_eq_zero_iff.mp hsq]
      have ha : a = olsIntercept s x y := by
        have hsq : (mean s y - (a + b * mean s x)) ^ 2 = 0 :=
          (mul_eq_zero.mp ht1).resolve_left hc.ne'
        have h0 := sq_eq_zero_iff.mp hsq
        unfold olsIntercept
        rw [hb] at h0
        linarith
      exact ⟨ha, hb⟩
    · rintro ⟨rfl, rfl⟩
      unfold olsIntercept
      ring

/-- PROVED. Prediction weights sum to `1`. -/
theorem predWeight_sum {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (x₀ : ℝ) :
    ∑ i ∈ s, predWeight s x x₀ i = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold predWeight
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hdiv : ∑ i ∈ s, (x₀ - mean s x) * dev s x i / S s x x =
      (x₀ - mean s x) / S s x x * ∑ i ∈ s, dev s x i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hdiv, sum_dev_eq_zero hs x]
  field_simp
  ring

/-- PROVED. Prediction weights reproduce `x₀` linearly: `∑ w_i(x₀) x_i = x₀`. -/
theorem predWeight_linear {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (hS : S s x x ≠ 0)
    (x₀ : ℝ) : ∑ i ∈ s, predWeight s x x₀ i * x i = x₀ := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hx : ∀ i, x i = dev s x i + mean s x := fun i => by unfold dev; ring
  have hsum : ∑ i ∈ s, predWeight s x x₀ i * x i =
      ∑ i ∈ s, (predWeight s x x₀ i * dev s x i + predWeight s x x₀ i * mean s x) :=
    sum_congr rfl fun i _ => by rw [hx i]; ring
  rw [hsum, sum_add_distrib, ← sum_mul, predWeight_sum hs x x₀, one_mul]
  have hpart : ∑ i ∈ s, predWeight s x x₀ i * dev s x i =
      (1 / (s.card : ℝ)) * (∑ i ∈ s, dev s x i) +
      ((x₀ - mean s x) / S s x x) * S s x x := by
    unfold predWeight S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hpart, sum_dev_eq_zero hs x]
  field_simp
  ring

/-- PROVED. The OLS prediction at `x₀` is the exact linear combination `∑ w_i(x₀) y_i`. -/
theorem olsPredict_eq_weighted_sum {s : Finset ι} (hs : s.Nonempty) (x y : ι → ℝ)
    (x₀ : ℝ) : olsPredict s x y x₀ = ∑ i ∈ s, predWeight s x x₀ i * y i := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hy : ∀ i, y i = dev s y i + mean s y := fun i => by unfold dev; ring
  have hsum : ∑ i ∈ s, predWeight s x x₀ i * y i =
      ∑ i ∈ s, (predWeight s x x₀ i * dev s y i + predWeight s x x₀ i * mean s y) :=
    sum_congr rfl fun i _ => by rw [hy i]; ring
  rw [hsum, sum_add_distrib, ← sum_mul, predWeight_sum hs x x₀, one_mul]
  have hpart : ∑ i ∈ s, predWeight s x x₀ i * dev s y i =
      (1 / (s.card : ℝ)) * (∑ i ∈ s, dev s y i) +
      ((x₀ - mean s x) / S s x x) * S s x y := by
    unfold predWeight S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hpart, sum_dev_eq_zero hs y]
  unfold olsPredict olsIntercept grad
  ring

/-- PROVED. Exact sum of squared prediction weights equals the leverage `1/n + (x₀ - x̄)² / S_xx`.
The distributional relation `Var(ŷ(x₀)) = σ² ∑ w_i(x₀)²` under independent homoscedastic errors
is recorded separately as a named premise in `docs/SOCIAL_BRAIN.md`. -/
theorem predWeight_sq_sum {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (hS : S s x x ≠ 0)
    (x₀ : ℝ) : ∑ i ∈ s, predWeight s x x₀ i ^ 2 = leverage s x x₀ := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hexp : ∑ i ∈ s, predWeight s x x₀ i ^ 2 =
      (s.card : ℝ) * (1 / (s.card : ℝ)) ^ 2 +
      2 * (1 / (s.card : ℝ)) * ((x₀ - mean s x) / S s x x) * (∑ i ∈ s, dev s x i) +
      ((x₀ - mean s x) / S s x x) ^ 2 * S s x x := by
    have h1 : ∑ i ∈ s, predWeight s x x₀ i ^ 2 =
        ∑ i ∈ s, ((1 / (s.card : ℝ)) ^ 2 +
          2 * (1 / (s.card : ℝ)) * ((x₀ - mean s x) / S s x x) * dev s x i +
          ((x₀ - mean s x) / S s x x) ^ 2 * (dev s x i * dev s x i)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold predWeight
      ring
    rw [h1, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    rfl
  rw [hexp, sum_dev_eq_zero hs x]
  unfold leverage
  field_simp
  ring

/-- PROVED. Adding an independent new observation's unit variance to the sum of squared
estimator weights yields `1 + 1/n + (x₀ - x̄)² / S_xx`. -/
theorem pred_error_var_factor {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (hS : S s x x ≠ 0)
    (x₀ : ℝ) : 1 + ∑ i ∈ s, predWeight s x x₀ i ^ 2 = predVarFactor s x x₀ := by
  rw [predWeight_sq_sum hs x hS x₀]
  rfl

/-- PROVED. Leverage is positive on any nonempty sample with `0 < S_xx`. -/
lemma leverage_pos {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ} (hS : 0 < S s x x) (x₀ : ℝ) :
    0 < leverage s x x₀ := by
  unfold leverage
  have h1 : 0 < 1 / (s.card : ℝ) := div_pos one_pos (Nat.cast_pos.mpr hs.card_pos)
  have h2 : 0 ≤ (x₀ - mean s x) ^ 2 / S s x x := div_nonneg (sq_nonneg _) hS.le
  linarith

/-- PROVED. Prediction variance increases strictly with squared distance `(x₀ - x̄)²`. -/
theorem predVar_strictMono_sq_dist {s : Finset ι} {x y : ι → ℝ}
    (hS : 0 < S s x x) (hrv : 0 < residVar s x y) (x₁ x₂ : ℝ) :
    (x₁ - mean s x) ^ 2 < (x₂ - mean s x) ^ 2 ↔ predVar s x y x₁ < predVar s x y x₂ := by
  unfold predVar predVarFactor leverage
  constructor <;> intro h
  · have hdiv : (x₁ - mean s x) ^ 2 / S s x x < (x₂ - mean s x) ^ 2 / S s x x :=
      div_lt_div_of_pos_right h hS
    nlinarith
  · have hlt : 1 + (1 / (s.card : ℝ) + (x₁ - mean s x) ^ 2 / S s x x) <
        1 + (1 / (s.card : ℝ) + (x₂ - mean s x) ^ 2 / S s x x) :=
      lt_of_mul_lt_mul_left h hrv.le
    have hdiv : (x₁ - mean s x) ^ 2 / S s x x < (x₂ - mean s x) ^ 2 / S s x x := by linarith
    exact (div_lt_div_iff_of_pos_right hS).mp hdiv

/-- PROVED. Prediction-interval half-width grows strictly with `(x₀ - x̄)²`. -/
theorem predHalfWidth_strictMono_sq_dist {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hS : 0 < S s x x) (hrv : 0 < residVar s x y) {t : ℝ} (ht : 0 < t) (x₁ x₂ : ℝ) :
    (x₁ - mean s x) ^ 2 < (x₂ - mean s x) ^ 2 ↔
      predHalfWidth s x y x₁ t < predHalfWidth s x y x₂ t := by
  rw [predVar_strictMono_sq_dist hS hrv x₁ x₂]
  unfold predHalfWidth
  have hp1 : 0 ≤ predVar s x y x₁ := by
    unfold predVar predVarFactor
    have := leverage_pos hs hS x₁
    nlinarith
  constructor <;> intro h
  · exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp1 h) ht
  · have hsq : Real.sqrt (predVar s x y x₁) < Real.sqrt (predVar s x y x₂) :=
      lt_of_mul_lt_mul_left h ht.le
    exact (Real.sqrt_lt_sqrt_iff hp1).mp hsq

/-- PROVED. The prediction interval is narrowest at the sample mean `x₀ = x̄` and strictly wider
at any extrapolated value `x₀ ≠ x̄`. -/
theorem predHalfWidth_min_at_mean {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hS : 0 < S s x x) (hrv : 0 < residVar s x y) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    predHalfWidth s x y (mean s x) t ≤ predHalfWidth s x y x₀ t ∧
      (x₀ ≠ mean s x → predHalfWidth s x y (mean s x) t < predHalfWidth s x y x₀ t) := by
  by_cases hx : x₀ = mean s x
  · subst hx
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  · have hsq : (mean s x - mean s x) ^ 2 < (x₀ - mean s x) ^ 2 := by
      rw [sub_self, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    have hlt := (predHalfWidth_strictMono_sq_dist hs hS hrv ht (mean s x) x₀).mp hsq
    exact ⟨hlt.le, fun _ => hlt⟩

/-- PROVED. At every `x₀`, the prediction-interval half-width strictly exceeds the confidence
interval half-width for the conditional mean. -/
theorem predHalfWidth_gt_meanHalfWidth {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hS : 0 < S s x x) (hrv : 0 < residVar s x y) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    meanHalfWidth s x y x₀ t < predHalfWidth s x y x₀ t := by
  unfold meanHalfWidth predHalfWidth meanVar predVar predVarFactor
  have hm0 : 0 ≤ residVar s x y * leverage s x x₀ :=
    mul_nonneg hrv.le (leverage_pos hs hS x₀).le
  have hlt : residVar s x y * leverage s x x₀ < residVar s x y * (1 + leverage s x x₀) := by
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hm0 hlt) ht

/-- PROVED. Even for arbitrarily large samples, the prediction-interval half-width exceeds the
irreducible residual standard error floor `t · √(s²)`. -/
theorem predHalfWidth_gt_irreducible {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ}
    (hS : 0 < S s x x) (hrv : 0 < residVar s x y) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    t * Real.sqrt (residVar s x y) < predHalfWidth s x y x₀ t := by
  unfold predHalfWidth predVar predVarFactor
  have hlev := leverage_pos hs hS x₀
  have hlt : residVar s x y < residVar s x y * (1 + leverage s x x₀) := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hrv.le hlt) ht

/-- PROVED. Back-transforming a symmetric log-scale interval `[ŷ - w, ŷ + w]` with base `b > 0`
gives a multiplicative interval `[b^ŷ / b^w, b^ŷ · b^w]` whose upper-to-lower ratio is `(b^w)²`. -/
theorem backtransform_multiplicative {b : ℝ} (hb : 0 < b) (yhat w : ℝ) :
    backtransformUpper b yhat w = backtransformPoint b yhat * b ^ w ∧
      backtransformLower b yhat w = backtransformPoint b yhat / b ^ w ∧
      backtransformUpper b yhat w / backtransformLower b yhat w = (b ^ w) ^ 2 := by
  unfold backtransformUpper backtransformLower backtransformPoint
  have h1 : b ^ (yhat + w) = b ^ yhat * b ^ w := Real.rpow_add hb yhat w
  have h2 : b ^ (yhat - w) = b ^ yhat / b ^ w := Real.rpow_sub hb yhat w
  have hpy : b ^ yhat ≠ 0 := (Real.rpow_pos_of_pos hb yhat).ne'
  have hpw : b ^ w ≠ 0 := (Real.rpow_pos_of_pos hb w).ne'
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp

/-- PROVED. Exact asymmetry identity on the original scale: the upper arm minus the lower arm
equals `b^ŷ · (b^(w/2) - b^(-w/2))²`. -/
theorem backtransform_asymmetric {b : ℝ} (hb : 0 < b) (yhat w : ℝ) :
    (backtransformUpper b yhat w - backtransformPoint b yhat) -
      (backtransformPoint b yhat - backtransformLower b yhat w) =
      b ^ yhat * (b ^ (w / 2) - b ^ (-(w / 2))) ^ 2 := by
  have hm := backtransform_multiplicative hb yhat w
  rw [hm.1, hm.2.1]
  unfold backtransformPoint
  have hpos : b ^ w = (b ^ (w / 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add hb]; ring_nf
  have hneg : (b ^ w)⁻¹ = (b ^ (-(w / 2))) ^ 2 := by
    rw [sq, ← Real.rpow_add hb, ← Real.rpow_neg hb.le]; ring_nf
  have hprod : b ^ (w / 2) * b ^ (-(w / 2)) = 1 := by
    rw [← Real.rpow_add hb]; simp
  rw [div_eq_mul_inv, hneg, hpos]
  calc b ^ yhat * (b ^ (w / 2)) ^ 2 - b ^ yhat - (b ^ yhat - b ^ yhat * (b ^ (-(w / 2))) ^ 2)
      = b ^ yhat * ((b ^ (w / 2)) ^ 2 - 2 * 1 + (b ^ (-(w / 2))) ^ 2) := by ring
    _ = b ^ yhat * ((b ^ (w / 2)) ^ 2 - 2 * (b ^ (w / 2) * b ^ (-(w / 2))) +
          (b ^ (-(w / 2))) ^ 2) := by rw [hprod]
    _ = b ^ yhat * (b ^ (w / 2) - b ^ (-(w / 2))) ^ 2 := by ring

/-- PROVED. For any base `b > 1` and positive log-scale half-width `w > 0`, the back-transformed
interval is strictly asymmetric on the original scale: its upper arm strictly exceeds its lower
arm. -/
theorem backtransform_upper_arm_gt_lower_arm {b : ℝ} (hb : 1 < b) (yhat : ℝ) {w : ℝ}
    (hw : 0 < w) :
    backtransformPoint b yhat - backtransformLower b yhat w <
      backtransformUpper b yhat w - backtransformPoint b yhat := by
  have hb0 : 0 < b := by linarith
  have hdiff := backtransform_asymmetric hb0 yhat w
  have hpy : 0 < b ^ yhat := Real.rpow_pos_of_pos hb0 yhat
  have hne : b ^ (w / 2) - b ^ (-(w / 2)) ≠ 0 := by
    have hlt : -(w / 2) < w / 2 := by linarith
    have hpow : b ^ (-(w / 2)) < b ^ (w / 2) := Real.rpow_lt_rpow_of_exponent_lt hb hlt
    linarith
  have hpos : 0 < b ^ yhat * (b ^ (w / 2) - b ^ (-(w / 2))) ^ 2 :=
    mul_pos hpy (sq_pos_of_ne_zero hne)
  linarith

/-- PROVED. The arithmetic midpoint of a back-transformed interval strictly exceeds the
geometric point prediction `b^ŷ` whenever `b > 1` and `w > 0`. -/
theorem backtransform_midpoint_gt_point {b : ℝ} (hb : 1 < b) (yhat : ℝ) {w : ℝ} (hw : 0 < w) :
    backtransformPoint b yhat <
      (backtransformLower b yhat w + backtransformUpper b yhat w) / 2 := by
  have h := backtransform_upper_arm_gt_lower_arm hb yhat hw
  linarith

/-- ILLUSTRATION (golden vector shared with `rust/social-brain/src/golden.rs`).
On `xs = [-1, 0, 1, 2]`, `ys = [0, 2, 1, 3]`, query `x₀ = 3`, `t = 2`, base `2`:
every OLS summary, prediction variance, half-width, and multiplicative span matches the Rust
test suite exactly. -/
theorem golden_ols_check :
    let s : Finset (Fin 4) := Finset.univ
    let x : Fin 4 → ℝ := ![-1, 0, 1, 2]
    let y : Fin 4 → ℝ := ![0, 2, 1, 3]
    mean s x = 1 / 2 ∧
      mean s y = 3 / 2 ∧
      S s x x = 5 ∧
      S s x y = 4 ∧
      grad s x y = 4 / 5 ∧
      olsIntercept s x y = 11 / 10 ∧
      sse s x y = 9 / 5 ∧
      residVar s x y = 9 / 10 ∧
      olsPredict s x y 3 = 7 / 2 ∧
      leverage s x 3 = 3 / 2 ∧
      predVarFactor s x 3 = 5 / 2 ∧
      predVar s x y 3 = 9 / 4 ∧
      predHalfWidth s x y 3 2 = 3 ∧
      backtransformUpper 2 (olsPredict s x y 3) (predHalfWidth s x y 3 2) /
        backtransformLower 2 (olsPredict s x y 3) (predHalfWidth s x y 3 2) = 64 := by
  intro s x y
  have hmx : mean s x = 1 / 2 := by
    simp [s, x, mean, Fin.sum_univ_four]; norm_num
  have hmy : mean s y = 3 / 2 := by
    simp [s, y, mean, Fin.sum_univ_four]; norm_num
  have hSxx : S s x x = 5 := by
    simp [s, x, S, dev, hmx, Fin.sum_univ_four]; norm_num
  have hSxy : S s x y = 4 := by
    simp [s, x, y, S, dev, hmx, hmy, Fin.sum_univ_four]; norm_num
  have hgrad : grad s x y = 4 / 5 := by
    rw [grad, hSxy, hSxx]
  have hint : olsIntercept s x y = 11 / 10 := by
    rw [olsIntercept, hmy, hgrad, hmx]; norm_num
  have hsse : sse s x y = 9 / 5 := by
    simp [s, x, y, sse, resid, dev, hmx, hmy, hgrad, Fin.sum_univ_four]; norm_num
  have hrv : residVar s x y = 9 / 10 := by
    rw [residVar, hsse]; simp [s]; norm_num
  have hpred : olsPredict s x y 3 = 7 / 2 := by
    rw [olsPredict, hint, hgrad]; norm_num
  have hlev : leverage s x 3 = 3 / 2 := by
    rw [leverage, hmx, hSxx]; simp [s]; norm_num
  have hfac : predVarFactor s x 3 = 5 / 2 := by
    rw [predVarFactor, hlev]; norm_num
  have hpv : predVar s x y 3 = 9 / 4 := by
    rw [predVar, hrv, hfac]; norm_num
  have hhw : predHalfWidth s x y 3 2 = 3 := by
    rw [predHalfWidth, hpv]
    have hsqrt : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  have hratio :
      backtransformUpper 2 (olsPredict s x y 3) (predHalfWidth s x y 3 2) /
        backtransformLower 2 (olsPredict s x y 3) (predHalfWidth s x y 3 2) = 64 := by
    rw [(backtransform_multiplicative (by norm_num : (0 : ℝ) < 2) _ _).2.2, hhw]
    norm_num
  exact ⟨hmx, hmy, hSxx, hSxy, hgrad, hint, hsse, hrv, hpred, hlev, hfac, hpv, hhw, hratio⟩

end

end Unification.Anthro.SocialBrain.Extrapolation
