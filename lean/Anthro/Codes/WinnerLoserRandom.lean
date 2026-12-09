/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Probabilistic contests with a winner effect: when does an order persist?

A stylised model with uncertain contests, extending `Anthro.Codes.WinnerLoser` (where the
higher standing always wins).

## Model (DEFINITION)

A group of people stands in a given linear order; `m` is the number of pairs
(`m = n (n - 1) / 2` for `n` people). Each round every pair meets once. Contests are
independent, and in a round in which the order has already stood for `k` rounds, the
higher-ranked party wins each contest with probability `1 - (1 - q) r^k`:

* `q` (with `1/2 < q ≤ 1` in the intended reading) is the base probability that the
  higher-ranked party wins;
* `r ∈ [0, 1]` is the winner effect: each round of confirmed order multiplies the chance of
  an upset by `r`. `r = 1` is no winner effect.

The order persists through a round iff every higher-ranked party wins. Under independence the
probability that the order persists for `t` rounds is

  `persist m q r t = ∏_{k < t} (1 - (1 - q) r^k)^m`.

That formula is the model's definition (it encodes the independence assumption); it is not
derived from a probability space here.

## Main results (PROVED unless marked)

All are facts about the product `persist`; no probability space is built.

* `persist_no_effect` (ILLUSTRATION, unfolding): with no winner effect (`r = 1`),
  `persist = q^(m t)`.
* `persist_tendsto_zero`: with no winner effect, `0 ≤ q < 1` and `m ≥ 1`, `persist m q 1 t`
  tends to `0`.
* `persist_antitone`: `persist` never rises with `t`.
* `persist_ge`: with a winner effect `0 ≤ r < 1` and `m (1 - q) ≤ 1 - r`, for every `t`,
  `persist m q r t ≥ 1 - m (1 - q) / (1 - r)`.
* `persist_bounded_below`: if `m (1 - q) < 1 - r`, there is `c > 0` with `c ≤ persist m q r t`
  for every `t`.
* `first_round` (ILLUSTRATION, unfolding): `persist m q r 1 = q^m`.

THESIS (reading): under the independence assumption, without a winner effect every order is
eventually overturned; with a strong enough one an order, once confirmed, persists forever with
probability bounded away from zero.
-/

namespace Anthro.Codes.WinnerLoserRandom

open Finset Filter Topology

/-- DEFINITION. Probability that the order persists for `t` rounds (independence assumed). -/
noncomputable def persist (m : ℕ) (q r : ℝ) (t : ℕ) : ℝ :=
  ∏ k ∈ range t, (1 - (1 - q) * r ^ k) ^ m

/-- ILLUSTRATION (unfolding the product). `persist m q r 1 = q^m`. -/
theorem first_round (m : ℕ) (q r : ℝ) : persist m q r 1 = q ^ m := by
  simp [persist]

/-- ILLUSTRATION (unfolding the product). Without a winner effect, `persist m q 1 t = q^(m t)`. -/
theorem persist_no_effect (m : ℕ) (q : ℝ) (t : ℕ) : persist m q 1 t = q ^ (m * t) := by
  unfold persist
  simp [← pow_mul]

/-- PROVED. Without a winner effect, with `0 ≤ q < 1` and `m ≥ 1`, persistence probability
tends to `0`. -/
theorem persist_tendsto_zero {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (persist m q 1) atTop (𝓝 0) := by
  have e : persist m q 1 = fun t => (q ^ m) ^ t :=
    funext fun t => by rw [persist_no_effect, pow_mul]
  rw [e]
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq0 _)
  exact pow_lt_one₀ hq0 hq1 (by omega)

/-- PROVED (helper). Each factor lies in `[0, 1]`. -/
lemma factor_mem {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ 1 - (1 - q) * r ^ k ∧ 1 - (1 - q) * r ^ k ≤ 1 := by
  have h1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
  have h2 : 0 ≤ r ^ k := pow_nonneg hr0 k
  constructor <;> nlinarith

/-- PROVED. Persistence probability never rises with the number of rounds. -/
theorem persist_antitone (m : ℕ) {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Antitone (persist m q r) := by
  apply antitone_nat_of_succ_le
  intro t
  unfold persist
  rw [prod_range_succ]
  have hf := factor_mem hq0 hq1 hr0 hr1 t
  have hP : 0 ≤ ∏ k ∈ range t, (1 - (1 - q) * r ^ k) ^ m :=
    prod_nonneg fun k _ => pow_nonneg (factor_mem hq0 hq1 hr0 hr1 k).1 _
  exact mul_le_of_le_one_right hP (pow_le_one₀ hf.1 hf.2)

/-- PROVED (helper). Weierstrass product inequality: `∏ (1 - a k) ≥ 1 - ∑ a k` for
`a k ∈ [0, 1]`. -/
lemma prod_one_sub_ge (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (t : ℕ) :
    1 - ∑ k ∈ range t, a k ≤ ∏ k ∈ range t, (1 - a k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, prod_range_succ]
    have hP0 : 0 ≤ ∏ k ∈ range t, (1 - a k) :=
      prod_nonneg fun k _ => by linarith [h1 k]
    have hP1 : ∏ k ∈ range t, (1 - a k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by linarith [h1 k]) fun k _ => by linarith [h0 k]
    nlinarith [h0 t, h1 t]

/-- PROVED. With a winner effect `0 ≤ r < 1`, `0 ≤ q ≤ 1` and `m (1 - q) ≤ 1 - r`,
persistence for every `t` rounds has probability at least `1 - m (1 - q) / (1 - r)`. -/
theorem persist_ge {m : ℕ} {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmr : m * (1 - q) ≤ 1 - r) (t : ℕ) :
    1 - m * (1 - q) / (1 - r) ≤ persist m q r t := by
  set a : ℕ → ℝ := fun k => m * (1 - q) * r ^ k
  have hrk : ∀ k, 0 ≤ r ^ k ∧ r ^ k ≤ 1 := fun k => ⟨pow_nonneg hr0 k, pow_le_one₀ hr0 hr1.le⟩
  have hc0 : 0 ≤ (m : ℝ) * (1 - q) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc1 : (m : ℝ) * (1 - q) ≤ 1 := by linarith
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg hc0 (hrk k).1
  have ha1 : ∀ k, a k ≤ 1 := fun k => by
    show (m : ℝ) * (1 - q) * r ^ k ≤ 1
    nlinarith [(hrk k).1, (hrk k).2]
  -- Bernoulli on each factor
  have hfac : ∀ k ∈ range t, 1 - a k ≤ (1 - (1 - q) * r ^ k) ^ m := by
    intro k _
    have := one_add_mul_le_pow (a := -((1 - q) * r ^ k)) (by nlinarith [(hrk k).1, (hrk k).2]) m
    show 1 - (m : ℝ) * (1 - q) * r ^ k ≤ _
    have e : 1 + (m : ℝ) * -((1 - q) * r ^ k) = 1 - m * (1 - q) * r ^ k := by ring
    rw [e, ← sub_eq_add_neg] at this
    exact this
  have hprod : ∏ k ∈ range t, (1 - a k) ≤ persist m q r t :=
    Finset.prod_le_prod₀ (fun k _ => by linarith [ha1 k]) hfac
  have hsum : ∑ k ∈ range t, a k ≤ m * (1 - q) / (1 - r) := by
    have hg : (∑ k ∈ range t, r ^ k) * (1 - r) = 1 - r ^ t := by
      have := geom_sum_mul r t
      linarith
    have hpos : 0 < 1 - r := by linarith
    rw [le_div_iff₀ hpos]
    simp only [a, ← mul_sum]
    rw [mul_assoc, hg]
    nlinarith [(hrk t).1]
  linarith [prod_one_sub_ge a ha0 ha1 t]

/-- PROVED. If `m (1 - q) < 1 - r` (with `0 ≤ r < 1`, `0 ≤ q ≤ 1`), there is `c > 0` with
persistence probability at least `c` for every number of rounds. -/
theorem persist_bounded_below {m : ℕ} {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hmr : m * (1 - q) < 1 - r) :
    ∃ c > 0, ∀ t, c ≤ persist m q r t := by
  refine ⟨1 - m * (1 - q) / (1 - r), ?_, persist_ge hq0 hq1 hr0 hr1 hmr.le⟩
  have hpos : 0 < 1 - r := by linarith
  show 0 < _
  rw [sub_pos, div_lt_one hpos]
  exact hmr

end Anthro.Codes.WinnerLoserRandom
