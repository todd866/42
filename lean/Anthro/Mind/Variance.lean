/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Variance under convex and concave payoffs, stylised

Jensen (1906, *Sur les fonctions convexes et les inégalités entre les valeurs moyennes*, Acta
Mathematica 30, 175–193 [verify]); Rothschild & Stiglitz (1970, *Increasing risk: I. A
definition*, Journal of Economic Theory 2, 225–243 [verify]); Nettle (2001, *Strong
imagination: madness, creativity and human nature*, Oxford University Press [verify]) and
Jamison (1993, *Touched with fire: manic-depressive illness and the artistic temperament*,
Free Press [verify]) for the reading of mood variability as a trade-off.

## Model (DEFINITION)

A person's output across occasions takes values `x i` with probabilities `w i` (a finite
distribution). The payoff of output `x` is `φ(x)`. A *mean-preserving spread* by factor `λ ≥ 1`
moves every outcome away from the mean `m`: `y i = m + λ (x i − m)`. Where the payoff is convex
(winner-take-all: only exceptional output pays) spreads help; where it is concave (diminishing
returns, or compounding as in `log`) they hurt.

## Main results

* `jensen_convex`, `jensen_concave` (BRIDGE, Jensen 1906): against a sure mean, any spread
  weakly raises expected payoff under a convex `φ` and weakly lowers it under a concave `φ`.
* `spread_raises` (PROVED): for convex `φ`, a mean-preserving spread by `λ ≥ 1` weakly raises
  expected payoff. `spread_lowers` (PROVED): for concave `φ` it weakly lowers it.
* `cubic_gain` (PROVED): for the S-shaped payoff `φ(x) = a x² − x³/3` (convex below `a`,
  concave above), the two-point spread `m ± d` changes expected payoff by exactly `d² (a − m)`.
* `cubic_crossover` (PROVED): for `d ≠ 0`, that spread helps iff `m < a` and hurts iff
  `m > a`: the crossover is the inflection point, for every size of spread.
* `spread_lowers_log` (PROVED): for positive growth factors, a mean-preserving spread lowers
  expected log growth. This is the concave case behind multiplicative luck.
-/

namespace Anthro.Mind.Variance

open Finset Set

variable {ι : Type*}

/-- DEFINITION. Mean of a finite distribution. -/
def mean (t : Finset ι) (w x : ι → ℝ) : ℝ := ∑ i ∈ t, w i * x i

/-- DEFINITION. Expected payoff. -/
def expPay (t : Finset ι) (w x : ι → ℝ) (φ : ℝ → ℝ) : ℝ := ∑ i ∈ t, w i * φ (x i)

/-- DEFINITION. Mean-preserving spread by factor `λ`. -/
def spread (t : Finset ι) (w x : ι → ℝ) (l : ℝ) (i : ι) : ℝ :=
  mean t w x + l * (x i - mean t w x)

/-- BRIDGE (Jensen 1906). Convex payoff: `φ(mean) ≤ E φ`. -/
theorem jensen_convex {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ConvexOn ℝ s φ) (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, x i ∈ s) : φ (mean t w x) ≤ expPay t w x φ := by
  simpa [mean, expPay, smul_eq_mul] using hφ.map_sum_le hw h1 hx

/-- BRIDGE (Jensen 1906). Concave payoff: `E φ ≤ φ(mean)`. -/
theorem jensen_concave {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ConcaveOn ℝ s φ) (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1)
    (hx : ∀ i ∈ t, x i ∈ s) : expPay t w x φ ≤ φ (mean t w x) := by
  simpa [mean, expPay, smul_eq_mul] using hφ.le_map_sum hw h1 hx

/-- PROVED (helper). The spread keeps the mean. -/
lemma mean_spread {t : Finset ι} {w x : ι → ℝ} (h1 : ∑ i ∈ t, w i = 1) (l : ℝ) :
    mean t w (spread t w x l) = mean t w x := by
  have hM : ∑ i ∈ t, w i * x i = mean t w x := rfl
  unfold spread
  generalize mean t w x = M at hM ⊢
  unfold mean
  have e : ∀ i, w i * (M + l * (x i - M)) = M * w i + l * (w i * x i) - l * M * w i :=
    fun i => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hM, h1]
  ring

/-- PROVED. Convex payoff on a convex set containing the original and spread outcomes: a
mean-preserving spread by `λ ≥ 1` weakly raises expected payoff. -/
theorem spread_raises {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ConvexOn ℝ s φ) (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {l : ℝ}
    (hl : 1 ≤ l) (hy : ∀ i ∈ t, spread t w x l i ∈ s) :
    expPay t w x φ ≤ expPay t w (spread t w x l) φ := by
  set m := mean t w x with hm
  have hl0 : 0 < l := by linarith
  have hmS : m ∈ s := by
    have := hφ.1.sum_mem hw h1 hy
    simp only [smul_eq_mul] at this
    rw [hm, ← mean_spread h1 l]
    exact this
  have hJ := jensen_convex hφ hw h1 hy
  rw [mean_spread h1] at hJ
  -- pointwise convexity: x i = (1/λ) y i + (1 − 1/λ) m
  have hpt : ∀ i ∈ t, φ (x i) ≤ (1 / l) * φ (spread t w x l i) + (1 - 1 / l) * φ m := by
    intro i hi
    have ha : 0 ≤ 1 / l := by positivity
    have hb : 0 ≤ 1 - 1 / l := by
      rw [sub_nonneg, div_le_one hl0]; exact hl
    have := hφ.2 (hy i hi) hmS ha hb (by ring)
    have e : (1 / l) • spread t w x l i + (1 - 1 / l) • m = x i := by
      simp only [smul_eq_mul, spread, ← hm]; field_simp; ring
    rw [e] at this
    simpa [smul_eq_mul] using this
  have hsum : expPay t w x φ ≤
      (1 / l) * expPay t w (spread t w x l) φ + (1 - 1 / l) * φ m := by
    unfold expPay
    calc ∑ i ∈ t, w i * φ (x i)
        ≤ ∑ i ∈ t, w i * ((1 / l) * φ (spread t w x l i) + (1 - 1 / l) * φ m) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi)
      _ = (1 / l) * ∑ i ∈ t, w i * φ (spread t w x l i) + (1 - 1 / l) * φ m *
            ∑ i ∈ t, w i := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = (1 / l) * ∑ i ∈ t, w i * φ (spread t w x l i) + (1 - 1 / l) * φ m := by
          rw [h1, mul_one]
  have hb : 0 ≤ 1 - 1 / l := by rw [sub_nonneg, div_le_one hl0]; exact hl
  have := mul_le_mul_of_nonneg_left hJ hb
  nlinarith

/-- PROVED. Concave payoff: a mean-preserving spread by `λ ≥ 1` weakly lowers expected payoff. -/
theorem spread_lowers {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ConcaveOn ℝ s φ) (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {l : ℝ}
    (hl : 1 ≤ l) (hy : ∀ i ∈ t, spread t w x l i ∈ s) :
    expPay t w (spread t w x l) φ ≤ expPay t w x φ := by
  have := spread_raises hφ.neg hw h1 hl hy
  simp only [expPay, Pi.neg_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff] at this
  exact this

/-- DEFINITION. The S-shaped payoff `a x² − x³/3`: convex below `a`, concave above. -/
noncomputable def cubic (a x : ℝ) : ℝ := a * x ^ 2 - x ^ 3 / 3

/-- PROVED. The two-point spread `m ± d` (probability `1/2` each) changes expected payoff by
exactly `d² (a − m)`. -/
theorem cubic_gain (a m d : ℝ) :
    (cubic a (m + d) + cubic a (m - d)) / 2 - cubic a m = d ^ 2 * (a - m) := by
  unfold cubic; ring

/-- PROVED. For `d ≠ 0`, the spread helps iff `m < a` and hurts iff `a < m`. -/
theorem cubic_crossover (a m : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (cubic a m < (cubic a (m + d) + cubic a (m - d)) / 2 ↔ m < a) ∧
      ((cubic a (m + d) + cubic a (m - d)) / 2 < cubic a m ↔ a < m) := by
  have h := cubic_gain a m d
  have hd2 : 0 < d ^ 2 := by positivity
  constructor
  · constructor
    · intro h'; by_contra hc; push Not at hc; nlinarith
    · intro h'; nlinarith
  · constructor
    · intro h'; by_contra hc; push Not at hc; nlinarith
    · intro h'; nlinarith

/-- PROVED. For positive growth factors whose spread stays positive, a mean-preserving spread
by `λ ≥ 1` weakly lowers expected log growth. -/
theorem spread_lowers_log {t : Finset ι} {w x : ι → ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    (h1 : ∑ i ∈ t, w i = 1) {l : ℝ} (hl : 1 ≤ l) (hy : ∀ i ∈ t, 0 < spread t w x l i) :
    expPay t w (spread t w x l) Real.log ≤ expPay t w x Real.log :=
  spread_lowers (strictConcaveOn_log_Ioi.concaveOn) hw h1 hl (fun i hi => hy i hi)

end Anthro.Mind.Variance
