/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Bank runs as a coordination failure (Diamond and Dybvig 1983)

A continuum (measure one) of depositors, each an individual, deposits one unit at date 0 in a
bank that the depositors jointly own (the bank is their arrangement, not an agent). The pooled
asset returns `R > 1` at date 2 per unit kept
invested, or `1` per unit liquidated at date 1. A fraction `λ ∈ (0, 1)` of depositors turn
out to be *impatient* (they value only date-1 consumption) and always withdraw at date 1; the
others are *patient* and choose between withdrawing at date 1 and waiting until date 2 (a
patient depositor who withdraws early can store the money, so she simply compares amounts).

The deposit contract promises `r₁` per depositor at date 1, paid in order of arrival
(*sequential service*) while assets last; whatever is left at date 2 is shared equally by those
who waited. When a fraction `f` of all depositors withdraws at date 1:

* if `f r₁ ≤ 1` every withdrawer receives `r₁`, and each who waited receives
  `R (1 - f r₁) / (1 - f)`;
* if `f r₁ > 1` the whole asset is liquidated; a withdrawer's expected receipt, over a random
  place in the queue, is `1 / f`, and those who waited receive nothing.

## Main results

* `noRun_iff`: with `λ r₁ ≤ 1`, "only the impatient withdraw" is an equilibrium iff
  `r₁ ≤ R (1 - λ r₁)/(1 - λ)`, equivalently `r₁ ≤ R / (1 + λ (R - 1))` (`noRun_iff'`).
* `run_equilibrium`: if `r₁ > 1`, "everyone withdraws" is an equilibrium.
* `two_equilibria`: if `1 < r₁ ≤ R / (1 + λ (R - 1))`, both are equilibria (the
  Diamond–Dybvig multiplicity).
* `no_run_pressure`: if `r₁ ≤ 1`, at every partial run `f ∈ [λ, 1)` waiting is strictly better,
  so a run cannot be sustained: `r₁ > 1` (liquidity insurance) is exactly what opens the door
  to runs.
* `suspension_eliminates_run`: if the deposit contract suspends payment once a fraction `λ` has withdrawn,
  and `r₁ < R (1 - λ r₁)/(1 - λ)`, waiting is strictly better for a patient depositor whatever
  others do; the run equilibrium disappears.
* `insurance_eliminates_run`: under deposit insurance, modelled (as in Diamond–Dybvig) as a
  guarantee that withdrawers get `r₁` and those who wait get the no-run amount
  `R (1 - λ r₁)/(1 - λ)` whatever others do, the same conclusion holds.

## Scope

The continuum makes an individual's own choice irrelevant to the payoffs; at `f = 1` with
`r₁ ≤ 1` the late payoff `R (1 - r₁)/0` is undefined, which is why the case `r₁ ≤ 1` is
stated through partial runs (`no_run_pressure`). Optimality of the contract (that the
first-best has `r₁ > 1` under relative risk aversion above one) is not formalised; insurance is
modelled by its guaranteed payoffs, not by the tax scheme that finances it.

## References

* D. W. Diamond and P. H. Dybvig (1983), "Bank runs, deposit insurance, and liquidity",
  *Journal of Political Economy* 91(3), 401–419.
-/

namespace FortyTwo.Economics.BankRuns

/-- DEFINITION. Parameters: impatient fraction `lam`, long return `R`, promised payment `r₁`. -/
structure Bank where
  lam : ℝ
  R : ℝ
  r₁ : ℝ
  lam_pos : 0 < lam
  lam_lt_one : lam < 1
  R_gt_one : 1 < R
  r₁_pos : 0 < r₁

namespace Bank

variable (B : Bank)

/-- DEFINITION. Expected date-1 receipt of a withdrawer when a fraction `f` withdraws. -/
noncomputable def early (f : ℝ) : ℝ := if f * B.r₁ ≤ 1 then B.r₁ else 1 / f

/-- DEFINITION. Date-2 receipt of a depositor who waits when a fraction `f < 1` withdraws
(zero once the assets are exhausted). -/
noncomputable def late (f : ℝ) : ℝ := if f * B.r₁ ≤ 1 then B.R * (1 - f * B.r₁) / (1 - f) else 0

/-- DEFINITION. The no-run outcome (only the impatient withdraw) is an equilibrium: patient
depositors weakly prefer to wait. -/
def NoRunEq : Prop := B.early B.lam ≤ B.late B.lam

/-- DEFINITION. The run outcome (everyone withdraws) is an equilibrium: a patient depositor
weakly prefers to withdraw. -/
def RunEq : Prop := B.late 1 ≤ B.early 1

/-- BRIDGE (Diamond and Dybvig 1983), proved here. With `λ r₁ ≤ 1`, no-run is an equilibrium
iff `r₁ ≤ R (1 - λ r₁)/(1 - λ)`. -/
theorem noRun_iff (h : B.lam * B.r₁ ≤ 1) :
    B.NoRunEq ↔ B.r₁ ≤ B.R * (1 - B.lam * B.r₁) / (1 - B.lam) := by
  simp only [NoRunEq, early, late, if_pos h]

/-- PROVED. The same condition, in closed form: `r₁ ≤ R / (1 + λ (R - 1))`. -/
theorem noRun_iff' (h : B.lam * B.r₁ ≤ 1) :
    B.NoRunEq ↔ B.r₁ ≤ B.R / (1 + B.lam * (B.R - 1)) := by
  have h1 : 0 < 1 - B.lam := by linarith [B.lam_lt_one]
  have h2 : 0 < 1 + B.lam * (B.R - 1) := by nlinarith [B.lam_pos, B.R_gt_one]
  rw [B.noRun_iff h, le_div_iff₀ h1, le_div_iff₀ h2]
  constructor <;> intro hh <;> nlinarith

/-- BRIDGE (Diamond and Dybvig 1983), proved here. If the contract promises more than the
liquidation value (`r₁ > 1`), everyone withdrawing is an equilibrium: the assets run out, waiting
yields nothing, withdrawing yields `1` in expectation. -/
theorem run_equilibrium (hr : 1 < B.r₁) : B.RunEq := by
  have : ¬ (1 : ℝ) * B.r₁ ≤ 1 := by linarith
  simp only [RunEq, early, late, if_neg this]
  norm_num

/-- BRIDGE (Diamond and Dybvig 1983), proved here. If `1 < r₁ ≤ R / (1 + λ (R - 1))`, both
no-run and run are equilibria. -/
theorem two_equilibria (hr : 1 < B.r₁) (hR : B.r₁ ≤ B.R / (1 + B.lam * (B.R - 1))) :
    B.NoRunEq ∧ B.RunEq := by
  have h2 : 0 < 1 + B.lam * (B.R - 1) := by nlinarith [B.lam_pos, B.R_gt_one]
  have hl : B.lam * B.r₁ ≤ 1 := by
    rw [le_div_iff₀ h2] at hR
    nlinarith [B.lam_pos, B.lam_lt_one, B.R_gt_one]
  exact ⟨(B.noRun_iff' hl).2 hR, B.run_equilibrium hr⟩

/-- PROVED. If `r₁ ≤ 1`, at every partial run `λ ≤ f < 1` waiting is strictly better than
withdrawing, so no run can be sustained. -/
theorem no_run_pressure (hr : B.r₁ ≤ 1) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    B.early f < B.late f := by
  have hfr : f * B.r₁ ≤ 1 := by nlinarith [B.r₁_pos]
  simp only [early, late, if_pos hfr]
  have h1 : 0 < 1 - f := by linarith
  rw [lt_div_iff₀ h1]
  have a : 1 - f ≤ 1 - f * B.r₁ := by nlinarith
  have b : B.R * (1 - f) ≤ B.R * (1 - f * B.r₁) :=
    mul_le_mul_of_nonneg_left a (by linarith [B.R_gt_one])
  have c : 1 - f < B.R * (1 - f) := by nlinarith [B.R_gt_one]
  have e : B.r₁ * (1 - f) ≤ 1 - f := by nlinarith
  linarith

/-! ### Suspension of convertibility and deposit insurance -/

/-- DEFINITION. The no-run date-2 payment `R (1 - λ r₁)/(1 - λ)`. -/
noncomputable def lateStar : ℝ := B.R * (1 - B.lam * B.r₁) / (1 - B.lam)

/-- DEFINITION. Suspension of convertibility at `λ`: when a fraction `f ≥ λ` asks to withdraw,
the first `λ` are paid `r₁` and the rest are paid at date 2 with those who waited. A patient
depositor who asks to withdraw is served with probability `λ / f`. -/
noncomputable def earlySusp (f : ℝ) : ℝ := B.lam / f * B.r₁ + (1 - B.lam / f) * B.lateStar

/-- BRIDGE (Diamond and Dybvig 1983, suspension of convertibility), proved here. With suspension at `λ` (the model presumes
`λ r₁ ≤ 1`, so the first `λ` can be paid; the inequality below does not use it), if `r₁ < R (1 - λ r₁)/(1 - λ)` then for every fraction `f ≥ λ` of
withdrawal requests, a patient depositor strictly prefers waiting (`lateStar`) to asking to
withdraw. Hence the run is not an equilibrium and no-run is the only one. -/
theorem suspension_eliminates_run (hlt : B.r₁ < B.lateStar) {f : ℝ} (hf : B.lam ≤ f) :
    B.earlySusp f < B.lateStar := by
  have hf0 : 0 < f := lt_of_lt_of_le B.lam_pos hf
  have hq : 0 < B.lam / f := div_pos B.lam_pos hf0
  unfold earlySusp
  nlinarith

/-- DEFINITION. Deposit insurance as guaranteed payoffs: withdrawers get `r₁` and those who
wait get `lateStar`, whatever the fraction withdrawing. -/
def earlyIns (_f : ℝ) : ℝ := B.r₁

/-- DEFINITION. Insured date-2 payoff. -/
noncomputable def lateIns (_f : ℝ) : ℝ := B.lateStar

/-- PROVED. Under deposit insurance, if `r₁ < R (1 - λ r₁)/(1 - λ)`, waiting is strictly
better for a patient depositor whatever others do, so the run is not an equilibrium. -/
theorem insurance_eliminates_run (hlt : B.r₁ < B.lateStar) :
    (∀ f, B.earlyIns f < B.lateIns f) ∧ ¬ (B.lateIns 1 ≤ B.earlyIns 1) := by
  refine ⟨fun f => hlt, fun h => ?_⟩
  exact absurd h (not_le.2 hlt)

end Bank

end FortyTwo.Economics.BankRuns
