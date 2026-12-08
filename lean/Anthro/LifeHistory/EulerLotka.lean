/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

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

lemma lotka_zero (m : Fin n → ℝ) : lotka m 0 = netReproductiveRate m := by
  simp [lotka, netReproductiveRate]

lemma Admissible.exists_pos {m : Fin n → ℝ} (h : Admissible m) : ∃ x, 0 < m x := by
  by_contra hc
  push Not at hc
  have : netReproductiveRate m ≤ 0 :=
    Finset.sum_nonpos fun x _ => hc x
  exact absurd h.total_pos (not_lt.mpr this)

lemma continuous_lotka (m : Fin n → ℝ) : Continuous (lotka m) := by
  unfold lotka
  fun_prop

/-- PROVED. The Euler–Lotka function is strictly decreasing in `r`. -/
theorem lotka_strictAnti {m : Fin n → ℝ} (h : Admissible m) : StrictAnti (lotka m) := by
  intro r₁ r₂ hr
  obtain ⟨x₀, hx₀⟩ := h.exists_pos
  unfold lotka
  apply Finset.sum_lt_sum
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
    apply exp_le_exp.mpr
    have : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    nlinarith
  · refine ⟨x₀, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ hx₀
    apply exp_lt_exp.mpr
    have : (0 : ℝ) < (x₀ : ℝ) + 1 := by positivity
    nlinarith

lemma lotka_le_of_nonneg {m : Fin n → ℝ} (h : Admissible m) {r : ℝ} (hr : 0 ≤ r) :
    lotka m r ≤ netReproductiveRate m * exp (-r) := by
  unfold lotka netReproductiveRate
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (h.nonneg x)
  apply exp_le_exp.mpr
  have : (0 : ℝ) ≤ (x : ℝ) := by positivity
  nlinarith

lemma one_le_lotka_at {m : Fin n → ℝ} (h : Admissible m) {x₀ : Fin n} (hx₀ : 0 < m x₀) :
    1 ≤ lotka m (log (m x₀) / ((x₀ : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (x₀ : ℝ) + 1 := by positivity
  generalize ha : log (m x₀) / ((x₀ : ℝ) + 1) = a
  have hterm : m x₀ * exp (-(a * ((x₀ : ℝ) + 1))) = 1 := by
    rw [← ha, div_mul_cancel₀ _ hpos.ne', exp_neg, exp_log hx₀]
    exact mul_inv_cancel₀ hx₀.ne'
  have hle : m x₀ * exp (-(a * ((x₀ : ℝ) + 1))) ≤ lotka m a := by
    unfold lotka
    exact Finset.single_le_sum (f := fun x : Fin n => m x * exp (-(a * ((x : ℝ) + 1))))
      (fun x _ => mul_nonneg (h.nonneg x) (exp_pos _).le) (Finset.mem_univ x₀)
  linarith

lemma lotka_le_one_at {m : Fin n → ℝ} (h : Admissible m) :
    lotka m (max 0 (log (netReproductiveRate m))) ≤ 1 := by
  have hR := h.total_pos
  refine (lotka_le_of_nonneg h (le_max_left _ _)).trans ?_
  have : exp (-(max 0 (log (netReproductiveRate m)))) ≤ exp (-(log (netReproductiveRate m))) :=
    exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
  calc netReproductiveRate m * exp (-(max 0 (log (netReproductiveRate m))))
        ≤ netReproductiveRate m * exp (-(log (netReproductiveRate m))) :=
        mul_le_mul_of_nonneg_left this hR.le
    _ = 1 := by rw [exp_neg, exp_log hR]; exact mul_inv_cancel₀ hR.ne'

/-- PROVED (BRIDGE: Euler–Lotka). A non-negative finite maternity schedule with positive total
has exactly one real growth rate `r` solving `∑ₓ m x · exp (-r (x+1)) = 1`. -/
theorem eulerLotka_existsUnique {m : Fin n → ℝ} (h : Admissible m) :
    ∃! r : ℝ, lotka m r = 1 := by
  obtain ⟨x₀, hx₀⟩ := h.exists_pos
  set a := log (m x₀) / ((x₀ : ℝ) + 1)
  set b := max 0 (log (netReproductiveRate m))
  have ha := one_le_lotka_at h hx₀
  have hb := lotka_le_one_at h
  have hab : a ≤ b := by
    by_contra hc
    push Not at hc
    have := lotka_strictAnti h hc
    linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' hab (continuous_lotka m).continuousOn
    ⟨hb, ha⟩
  exact ⟨r, hr, fun r' hr' => (lotka_strictAnti h).injective (hr'.trans hr.symm)⟩

/-- PROVED. The Euler–Lotka root is positive iff the net reproductive rate exceeds one. -/
theorem eulerLotka_root_pos_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : 0 < r ↔ 1 < netReproductiveRate m := by
  rw [← lotka_zero, ← hr]
  exact (lotka_strictAnti h).lt_iff_gt.symm

/-- PROVED. The Euler–Lotka root is zero iff the net reproductive rate is one. -/
theorem eulerLotka_root_zero_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : r = 0 ↔ netReproductiveRate m = 1 := by
  rw [← lotka_zero, ← hr]
  exact (lotka_strictAnti h).injective.eq_iff.symm.trans eq_comm

/-- PROVED. The Euler–Lotka root is negative iff the net reproductive rate is below one. -/
theorem eulerLotka_root_neg_iff {m : Fin n → ℝ} (h : Admissible m) {r : ℝ}
    (hr : lotka m r = 1) : r < 0 ↔ netReproductiveRate m < 1 := by
  rw [← lotka_zero, ← hr]
  exact (lotka_strictAnti h).lt_iff_gt.symm

/-- PROVED. Comparison of two admissible schedules `m, m'` with Euler–Lotka roots `r, r'`:
`r < r'` iff the new schedule, discounted at the old growth rate, exceeds one; equivalently
iff `∑ₓ (m' x - m x) e^{-r(x+1)} > 0`. -/
theorem eulerLotka_root_lt_iff {m m' : Fin n → ℝ} (h' : Admissible m')
    {r r' : ℝ} (hr : lotka m r = 1) (hr' : lotka m' r' = 1) :
    r < r' ↔ 0 < ∑ x : Fin n, (m' x - m x) * exp (-(r * ((x : ℝ) + 1))) := by
  have hdiff : ∑ x : Fin n, (m' x - m x) * exp (-(r * ((x : ℝ) + 1))) =
      lotka m' r - lotka m r := by
    unfold lotka
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff, hr, sub_pos, ← hr']
  exact (lotka_strictAnti h').lt_iff_gt.symm

/-- PROVED. Two admissible schedules that agree at every age have the same Euler–Lotka root.
Stated with an explicit support condition so that it applies to survivorship changes at ages
with zero fecundity: if `m x = l x * b x` and `m' x = l' x * b x`, and `l, l'` agree wherever
`b x ≠ 0`, the roots coincide. -/
theorem eulerLotka_root_eq_of_eq_on_support {l l' b : Fin n → ℝ}
    (hl : ∀ x, b x ≠ 0 → l x = l' x)
    {r r' : ℝ} (h' : Admissible (fun x => l' x * b x))
    (hr : lotka (fun x => l x * b x) r = 1) (hr' : lotka (fun x => l' x * b x) r' = 1) :
    r = r' := by
  have hm : (fun x => l x * b x) = (fun x => l' x * b x) := by
    funext x
    by_cases hb : b x = 0
    · simp [hb]
    · rw [hl x hb]
  rw [hm] at hr
  exact (lotka_strictAnti h').injective (hr.trans hr'.symm)

end

end Anthro.LifeHistory.EulerLotka
