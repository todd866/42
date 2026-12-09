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

* `noRun_iff'`: with `λ r₁ ≤ 1`, "only the impatient withdraw" is an equilibrium iff
  `r₁ ≤ R / (1 + λ (R - 1))`, i.e. `r₁ ≤ R (1 - λ r₁)/(1 - λ)`.
* `run_iff`: a run is self-fulfilling iff `r₁ > 1`.
* `two_equilibria`: if `1 < r₁ ≤ R / (1 + λ (R - 1))`, both are equilibria (the
  Diamond–Dybvig multiplicity).
* `no_run_pressure`: if `r₁ ≤ 1`, at every partial run `f < 1` waiting is strictly better; this
  is the hard half of `run_iff`: `r₁ > 1` (liquidity insurance beyond the liquidation value) is
  exactly what makes runs self-fulfilling.
* `suspension_eliminates_run`: if the deposit contract suspends payment once a fraction `λ` has
  withdrawn, and `r₁ < R (1 - λ r₁)/(1 - λ)`, then for every fraction `f ≥ λ` of withdrawal
  requests, asking to withdraw pays a patient depositor strictly less than `lateStar`. No
  equilibrium of the suspension game is formalised.
* `insurance_eliminates_run` (ILLUSTRATION): with deposit insurance modelled as guaranteed
  payoffs, the same conclusion is immediate from the definitions.
* `tax_insurance_eliminates_run`: with insurance financed by a tax on date-1 withdrawals
  (withheld at source, so only `λ r₁` is ever liquidated), waiting is strictly better at every
  `λ ≤ f < 1`, so no self-fulfilling run exists; payoffs are derived from the accounting.

## Scope

The continuum makes an individual's own choice irrelevant to the payoffs. At `f = 1` with
`r₁ ≤ 1` the late payoff `R (1 - r₁)/0` is undefined, so the run equilibrium (`RunEq`) is
defined through near-total withdrawal: waiting is weakly worse for every `f` close enough to
`1`. Optimality of the contract (that the first-best has `r₁ > 1` under relative risk aversion
above one) is not formalised; insurance is modelled by its guaranteed payoffs, not by the tax
that finances it.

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

/-- DEFINITION. A run is self-fulfilling: once withdrawals are close enough to total
(`f₀ < f < 1`), a patient depositor weakly prefers to withdraw too. (At `f = 1` itself the
continuum payoff to waiting is undefined when `r₁ ≤ 1`, so the run equilibrium is stated through
near-total withdrawal.) -/
def RunEq : Prop := ∃ f₀ < 1, ∀ f, f₀ < f → f < 1 → B.late f ≤ B.early f

/-- DEFINITION (unfolded). With `λ r₁ ≤ 1`, no-run is an equilibrium iff
`r₁ ≤ R (1 - λ r₁)/(1 - λ)`. -/
theorem noRun_iff (h : B.lam * B.r₁ ≤ 1) :
    B.NoRunEq ↔ B.r₁ ≤ B.R * (1 - B.lam * B.r₁) / (1 - B.lam) := by
  simp only [NoRunEq, early, late, if_pos h]

/-- BRIDGE (Diamond and Dybvig 1983), proved here. With `λ r₁ ≤ 1`, the no-run outcome is an
equilibrium iff `r₁ ≤ R / (1 + λ (R - 1))`. -/
theorem noRun_iff' (h : B.lam * B.r₁ ≤ 1) :
    B.NoRunEq ↔ B.r₁ ≤ B.R / (1 + B.lam * (B.R - 1)) := by
  have h1 : 0 < 1 - B.lam := by linarith [B.lam_lt_one]
  have h2 : 0 < 1 + B.lam * (B.R - 1) := by nlinarith [B.lam_pos, B.R_gt_one]
  rw [B.noRun_iff h, le_div_iff₀ h1, le_div_iff₀ h2]
  constructor <;> intro hh <;> nlinarith

/-- PROVED. If `r₁ ≤ 1`, at every partial run `0 ≤ f < 1` waiting is strictly better than
withdrawing. -/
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

/-- BRIDGE (Diamond and Dybvig 1983), proved here. A run is self-fulfilling iff the contract
promises more than the liquidation value, `r₁ > 1`. Then, once withdrawals exceed `1 / r₁` the
assets run out, waiting yields nothing and withdrawing yields `1 / f > 0` in expectation. -/
theorem run_iff : B.RunEq ↔ 1 < B.r₁ := by
  constructor
  · rintro ⟨f₀, hf₀, h⟩
    by_contra hr
    push Not at hr
    set f := (max f₀ 0 + 1) / 2 with hf
    have hm : max f₀ 0 < 1 := max_lt hf₀ one_pos
    have := h f (by have := le_max_left f₀ 0; linarith) (by linarith)
    have := B.no_run_pressure hr (f := f) (by have := le_max_right f₀ 0; linarith) (by linarith)
    linarith
  · intro hr
    refine ⟨1 / B.r₁, by rw [div_lt_one B.r₁_pos]; exact hr, fun f hf hf1 => ?_⟩
    have hf0 : 0 < f := lt_trans (by positivity) hf
    have hfr : ¬ f * B.r₁ ≤ 1 := by
      rw [div_lt_iff₀ B.r₁_pos] at hf; linarith
    simp only [early, late, if_neg hfr]
    positivity

/-- PROVED. If `r₁ > 1`, the run is self-fulfilling (one direction of `run_iff`). -/
theorem run_equilibrium (hr : 1 < B.r₁) : B.RunEq := B.run_iff.2 hr

/-- BRIDGE (Diamond and Dybvig 1983), proved here. If `1 < r₁ ≤ R / (1 + λ (R - 1))`, both
the no-run outcome and a self-fulfilling run are equilibria. -/
theorem two_equilibria (hr : 1 < B.r₁) (hR : B.r₁ ≤ B.R / (1 + B.lam * (B.R - 1))) :
    B.NoRunEq ∧ B.RunEq := by
  have h2 : 0 < 1 + B.lam * (B.R - 1) := by nlinarith [B.lam_pos, B.R_gt_one]
  have hl : B.lam * B.r₁ ≤ 1 := by
    rw [le_div_iff₀ h2] at hR
    nlinarith [B.lam_pos, B.lam_lt_one, B.R_gt_one]
  exact ⟨(B.noRun_iff' hl).2 hR, B.run_equilibrium hr⟩

/-! ### Suspension of convertibility and deposit insurance -/

/-- DEFINITION. The no-run date-2 payment `R (1 - λ r₁)/(1 - λ)`. -/
noncomputable def lateStar : ℝ := B.R * (1 - B.lam * B.r₁) / (1 - B.lam)

/-- DEFINITION. Suspension of convertibility at `λ`: when a fraction `f ≥ λ` asks to withdraw,
the first `λ` are paid `r₁` and the rest are paid at date 2 with those who waited. A patient
depositor who asks to withdraw is served with probability `λ / f`. -/
noncomputable def earlySusp (f : ℝ) : ℝ := B.lam / f * B.r₁ + (1 - B.lam / f) * B.lateStar

/-- PROVED (cf. Diamond and Dybvig 1983, suspension of convertibility). With
suspension at `λ` (the model presumes `λ r₁ ≤ 1`, so the first `λ` can be paid; the inequality
below does not use it), if `r₁ < R (1 - λ r₁)/(1 - λ)` then for every fraction `f ≥ λ` of
withdrawal requests, a patient depositor strictly prefers waiting (`lateStar`) to asking to
withdraw. No equilibrium of the suspension game is formalised. -/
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

/-- ILLUSTRATION. Under deposit insurance modelled as guaranteed payoffs, if
`r₁ < R (1 - λ r₁)/(1 - λ)`, waiting is strictly better whatever others do. The conclusion is
the hypothesis read through the definitions: insurance is modelled here, not derived from the
tax that finances it. -/
theorem insurance_eliminates_run (hlt : B.r₁ < B.lateStar) :
    ∀ f, B.earlyIns f < B.lateIns f := fun _ => hlt

/-! ### Deposit insurance financed by a tax on withdrawals

Diamond and Dybvig implement insurance by a tax on date-1 withdrawals that depends on the
fraction `f` withdrawing. Here the tax is withheld at source: a withdrawer's claim `r₁` is
reduced by `tax f`, so only the net amount is liquidated, and what is not liquidated stays
invested for those who wait. The rate is chosen so that, whatever `f ≥ λ`, the amount liquidated
is the no-run amount `λ r₁`. The payoffs below are computed from this accounting, not assumed. -/

/-- DEFINITION. The withdrawal tax: zero up to the impatient fraction, then
`r₁ - λ r₁ / f`. -/
noncomputable def tax (f : ℝ) : ℝ := if f ≤ B.lam then 0 else B.r₁ - B.lam * B.r₁ / f

/-- DEFINITION. After-tax date-1 receipt. -/
noncomputable def earlyTax (f : ℝ) : ℝ := B.r₁ - B.tax f

/-- DEFINITION. Amount liquidated at date 1: withdrawers times their after-tax receipt. -/
noncomputable def liquidated (f : ℝ) : ℝ := f * B.earlyTax f

/-- DEFINITION. Date-2 receipt of each depositor who waits: the return on what was not
liquidated, shared among the `1 - f` who waited. -/
noncomputable def lateTax (f : ℝ) : ℝ := B.R * (1 - B.liquidated f) / (1 - f)

/-- DEFINITION. A self-fulfilling run under the tax scheme (as `RunEq`, with taxed payoffs). -/
def RunEqTax : Prop := ∃ f₀ < 1, ∀ f, f₀ < f → f < 1 → B.lateTax f ≤ B.earlyTax f

/-- PROVED (helper). For `f ≥ λ` the amount liquidated is exactly `λ r₁`. -/
lemma liquidated_eq {f : ℝ} (hf : B.lam ≤ f) : B.liquidated f = B.lam * B.r₁ := by
  have hf0 : 0 < f := lt_of_lt_of_le B.lam_pos hf
  unfold liquidated earlyTax tax
  split_ifs with h
  · have : f = B.lam := le_antisymm h hf
    subst this; ring
  · field_simp; ring

/-- BRIDGE (Diamond and Dybvig 1983, deposit insurance financed by taxation), proved here.
Suppose `λ r₁ < 1` and the contract satisfies the strict no-run condition
`r₁ < R (1 - λ r₁)/(1 - λ)`. Under the withdrawal tax, for every fraction `λ ≤ f < 1` of
withdrawals a patient depositor strictly prefers to wait; hence no self-fulfilling run exists,
and only-the-impatient-withdraw remains an equilibrium (at `f = λ` nobody is taxed). -/
theorem tax_insurance_eliminates_run (hl : B.lam * B.r₁ < 1) (hlt : B.r₁ < B.lateStar) :
    (∀ f, B.lam ≤ f → f < 1 → B.earlyTax f < B.lateTax f) ∧ ¬ B.RunEqTax ∧
      B.earlyTax B.lam = B.r₁ ∧ B.earlyTax B.lam < B.lateTax B.lam := by
  have hlam1 : 0 < 1 - B.lam := by linarith [B.lam_lt_one]
  have key : ∀ f, B.lam ≤ f → f < 1 → B.earlyTax f < B.lateTax f := by
    intro f hf hf1
    have hf0 : 0 < f := lt_of_lt_of_le B.lam_pos hf
    have h1f : 0 < 1 - f := by linarith
    -- after-tax receipt is at most `r₁`
    have he : B.earlyTax f ≤ B.r₁ := by
      unfold earlyTax tax
      split_ifs
      · linarith
      · have : B.lam * B.r₁ / f ≤ B.r₁ := by
          rw [div_le_iff₀ hf0]; nlinarith [B.r₁_pos]
        linarith
    -- waiting pays at least the no-run amount
    have hl2 : B.lateStar ≤ B.lateTax f := by
      unfold lateTax lateStar
      rw [B.liquidated_eq hf]
      have hpos : 0 ≤ B.R * (1 - B.lam * B.r₁) := by nlinarith [B.R_gt_one]
      exact div_le_div_of_nonneg_left hpos h1f (by linarith)
    linarith
  refine ⟨key, ?_, ?_, ?_⟩
  · rintro ⟨f₀, hf₀, h⟩
    set f := (max f₀ B.lam + 1) / 2 with hfd
    have hm : max f₀ B.lam < 1 := max_lt hf₀ B.lam_lt_one
    have h1 := h f (by have := le_max_left f₀ B.lam; linarith) (by linarith)
    have h2 := key f (by have := le_max_right f₀ B.lam; linarith) (by linarith)
    linarith
  · simp [earlyTax, tax]
  · exact key _ le_rfl B.lam_lt_one

end Bank

end FortyTwo.Economics.BankRuns
