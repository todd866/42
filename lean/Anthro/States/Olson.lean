/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Olson's roving and stationary bandits

M. Olson (1993), "Dictatorship, democracy, and development", *American Political Science Review*
87(3):567–576, doi 10.2307/2938736. A ruler (a person) taxes producers (persons) at rate `t`.
Producers' effort, and so output, falls as the tax rises.

## A ruler who stays (`stationary_tax_max`)

With output `A·(1 - t)^ε` (`ε > 0` the responsiveness of effort to the tax), revenue per period is
`A·t·(1 - t)^ε`. A ruler who collects it every period maximises it at `t* = 1/(1 + ε) < 1`
(BRIDGE: the standard revenue-maximising tax under a constant-elasticity response [verify
source]).

## A ruler with horizon `δ` (`horizon_tax`, `horizon_comparative_static`)

This period's output is already produced (effort is sunk), so taxing it does not reduce it; it is
normalised to the untaxed level `A`.
Future output responds to the rate the ruler sets. A ruler who weighs the future by `δ ∈ [0, 1]`
(the chance of still ruling, or patience) and sets one rate `t` gets, per unit of `A`, with the
linear response `ε = 1`,

`J(t) = (1 - δ)·t + δ·t·(1 - t) = t - δ·t²`.

* `δ ≤ 1/2`: `t* = 1`, the ruler takes everything (a **roving bandit**; `δ = 0` is the extreme).
* `δ > 1/2`: `t* = 1/(2δ) < 1`, the unique maximiser.
* So `t*(δ) = min(1, 1/(2δ))` for `δ > 0`, and for `1/2 ≤ δ₁ < δ₂`, `t*(δ₂) < t*(δ₁)`
  (`horizon_comparative_static`; its second conjunct restates this for the untaxed share
  `1 - t*`). Reading (not part of the statement): with the linear response, future output is
  `A·(1 - t*)`, so it is higher.
* `roving_bandit`: at `δ = 0`, `t = 1` is the unique maximiser of `J` on `[0, 1]`.

The horizon model is a stylised reading of Olson's argument, not his equations.
-/

namespace Unification.Anthro.States.Olson

noncomputable section

/-! ## Stationary ruler, general effort response -/

/-- Revenue per unit of `A` at tax `t` when output is `(1 - t)^ε`. -/
def revenue (ε t : ℝ) : ℝ := t * (1 - t) ^ ε

/-- **Revenue-maximising tax.** For `ε > 0` and `t ∈ [0, 1]`,
`revenue ε t ≤ revenue ε (1/(1+ε))`; and `1/(1+ε) < 1`. -/
theorem stationary_tax_max {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    revenue ε t ≤ revenue ε (1 / (1 + ε)) ∧ 1 / (1 + ε) < 1 := by
  have ha : 0 < 1 + ε := by linarith
  refine ⟨?_, by rw [div_lt_one ha]; linarith⟩
  set a := 1 + ε with ha_def
  set w₁ := 1 / a
  set w₂ := ε / a
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]; field_simp; ring
  have h1t : 0 ≤ 1 - t := by linarith
  -- weighted AM-GM
  have amgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (mul_nonneg ht0 ha.le) (mul_nonneg h1t (div_pos ha hε).le) hw
  have hrhs : w₁ * (t * a) + w₂ * ((1 - t) * (a / ε)) = 1 := by
    simp only [w₁, w₂]; field_simp; ring
  rw [hrhs, Real.mul_rpow ht0 ha.le, Real.mul_rpow h1t (div_pos ha hε).le] at amgm
  set C := a ^ w₁ * (a / ε) ^ w₂ with hC
  have hCpos : 0 < C := by positivity
  set g : ℝ → ℝ := fun s => s ^ w₁ * (1 - s) ^ w₂ with hg
  have hgt : g t * C ≤ 1 := by
    simp only [g, C]
    calc t ^ w₁ * (1 - t) ^ w₂ * (a ^ w₁ * (a / ε) ^ w₂)
        = t ^ w₁ * a ^ w₁ * ((1 - t) ^ w₂ * (a / ε) ^ w₂) := by ring
      _ ≤ 1 := amgm
  -- equality at t* = 1/a
  have hstar1 : (1 / a) * a = 1 := by field_simp
  have hstar2 : (1 - 1 / a) * (a / ε) = 1 := by
    simp only [a]; field_simp; ring
  have hgstar : g (1 / a) * C = 1 := by
    simp only [g, C]
    have e1 : (1 / a) ^ w₁ * a ^ w₁ = 1 := by
      rw [← Real.mul_rpow (by positivity) ha.le, hstar1, Real.one_rpow]
    have e2 : (1 - 1 / a) ^ w₂ * (a / ε) ^ w₂ = 1 := by
      have : 0 ≤ 1 - 1 / a := by
        rw [sub_nonneg, div_le_one ha]; linarith
      rw [← Real.mul_rpow this (div_pos ha hε).le, hstar2, Real.one_rpow]
    calc (1 / a) ^ w₁ * (1 - 1 / a) ^ w₂ * (a ^ w₁ * (a / ε) ^ w₂)
        = ((1 / a) ^ w₁ * a ^ w₁) * ((1 - 1 / a) ^ w₂ * (a / ε) ^ w₂) := by ring
      _ = 1 := by rw [e1, e2, one_mul]
  have hle : g t ≤ g (1 / a) := by
    have := hgt.trans hgstar.ge
    exact le_of_mul_le_mul_right this hCpos
  -- raise to the power `a`
  have hpow : ∀ s, 0 ≤ s → s ≤ 1 → g s ^ a = revenue ε s := by
    intro s hs0 hs1
    have h1s : 0 ≤ 1 - s := by linarith
    simp only [g, revenue]
    rw [Real.mul_rpow (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg h1s _),
      ← Real.rpow_mul hs0, ← Real.rpow_mul h1s]
    have e1 : w₁ * a = 1 := by simp only [w₁]; field_simp
    have e2 : w₂ * a = ε := by simp only [w₂]; field_simp
    rw [e1, e2, Real.rpow_one]
  have hstar0 : 0 ≤ 1 / a := by positivity
  have hstar1' : 1 / a ≤ 1 := by rw [div_le_one ha]; linarith
  rw [← hpow t ht0 ht1, ← hpow (1 / a) hstar0 hstar1']
  exact Real.rpow_le_rpow (by positivity) hle ha.le

/-! ## Ruler with horizon `δ`, linear response -/

/-- The ruler's objective with horizon `δ` and linear response: `(1-δ)t + δ t (1-t)`. -/
def horizonObjective (δ t : ℝ) : ℝ := (1 - δ) * t + δ * (t * (1 - t))

open Classical in
/-- The optimal tax: `1` for `δ ≤ 1/2`, `1/(2δ)` otherwise (that is, `min(1, 1/(2δ))` for
`δ > 0`). -/
def optimalTax (δ : ℝ) : ℝ := if δ ≤ 1 / 2 then 1 else 1 / (2 * δ)

theorem optimalTax_of_le {δ : ℝ} (h : δ ≤ 1 / 2) : optimalTax δ = 1 := by
  unfold optimalTax; simp only [h, ↓reduceIte]

theorem optimalTax_of_gt {δ : ℝ} (h : 1 / 2 < δ) : optimalTax δ = 1 / (2 * δ) := by
  unfold optimalTax; simp only [not_le.2 h, ↓reduceIte]

/-- **Optimal tax with horizon `δ`.** For `δ ≥ 0` and `t ∈ [0, 1]`, the objective at `t` is at
most its value at `optimalTax δ ∈ [0, 1]`; for `δ ≤ 1/2` that tax is `1`, and for `δ > 1/2` it
is `1/(2δ) < 1` and the maximiser is unique. -/
theorem horizon_tax {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (0 ≤ optimalTax δ ∧ optimalTax δ ≤ 1) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → horizonObjective δ t ≤ horizonObjective δ (optimalTax δ)) ∧
    (δ ≤ 1 / 2 → optimalTax δ = 1) ∧
    (1 / 2 < δ → optimalTax δ = 1 / (2 * δ) ∧ optimalTax δ < 1 ∧
      ∀ t, 0 ≤ t → t ≤ 1 → horizonObjective δ t = horizonObjective δ (optimalTax δ) →
        t = optimalTax δ) := by
  refine ⟨?_, ?_, optimalTax_of_le, fun h => ?_⟩
  · rcases le_or_gt δ (1 / 2) with hh | hh
    · rw [optimalTax_of_le hh]; norm_num
    · rw [optimalTax_of_gt hh]
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  · intro t ht0 ht1
    rcases le_or_gt δ (1 / 2) with hh | hh
    · rw [optimalTax_of_le hh]
      unfold horizonObjective
      nlinarith [mul_nonneg (sub_nonneg.2 ht1)
        (sub_nonneg.2 (show δ * (1 + t) ≤ 1 by nlinarith))]
    · rw [optimalTax_of_gt hh]
      have hδpos : 0 < δ := by linarith
      have hkey : horizonObjective δ (1 / (2 * δ)) - horizonObjective δ t =
          δ * (t - 1 / (2 * δ)) ^ 2 := by
        unfold horizonObjective; field_simp; ring
      nlinarith [mul_nonneg hδpos.le (sq_nonneg (t - 1 / (2 * δ)))]
  · have hδpos : 0 < δ := by linarith
    have hlt : 1 / (2 * δ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [optimalTax_of_gt h]
    refine ⟨rfl, hlt, fun t _ _ heq => ?_⟩
    have hkey : horizonObjective δ (1 / (2 * δ)) - horizonObjective δ t =
        δ * (t - 1 / (2 * δ)) ^ 2 := by
      unfold horizonObjective; field_simp; ring
    rw [heq, sub_self] at hkey
    have h0 : (t - 1 / (2 * δ)) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hkey.symm with h' | h'
      · linarith
      · exact h'
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0
    linarith

/-- **Longer horizon, lower tax.** For `1/2 ≤ δ₁ < δ₂`: `optimalTax δ₂ < optimalTax δ₁`, and
the same fact for the untaxed share, `1 - optimalTax δ₁ < 1 - optimalTax δ₂`. Output is not
mentioned. -/
theorem horizon_comparative_static {δ₁ δ₂ : ℝ} (h1 : 1 / 2 ≤ δ₁) (h12 : δ₁ < δ₂) :
    optimalTax δ₂ < optimalTax δ₁ ∧ 1 - optimalTax δ₁ < 1 - optimalTax δ₂ := by
  have hpos1 : 0 < δ₁ := by linarith
  have h2 : 1 / 2 < δ₂ := by linarith
  have hlt2 : 1 / (2 * δ₂) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [optimalTax_of_gt h2]
  rcases eq_or_lt_of_le h1 with heq | hgt
  · rw [optimalTax_of_le heq.ge]
    exact ⟨hlt2, by linarith⟩
  · rw [optimalTax_of_gt hgt]
    have hlt : 1 / (2 * δ₂) < 1 / (2 * δ₁) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    exact ⟨hlt, by linarith⟩

/-- **The roving bandit takes everything.** With no weight on the future (`δ = 0`) the optimal
tax is `1`, and `t = 1` is the unique maximiser of the objective on `[0, 1]`: every `t` in
`[0, 1]` does no better, and any `t` in `[0, 1]` that does as well is `1`. -/
theorem roving_bandit :
    optimalTax 0 = 1 ∧ 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, horizonObjective 0 t ≤ horizonObjective 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, horizonObjective 0 t = horizonObjective 0 1 → t = 1) := by
  refine ⟨optimalTax_of_le (by norm_num), ⟨by norm_num, le_rfl⟩, fun t ht => ?_,
    fun t ht h => ?_⟩ <;> obtain ⟨-, ht1⟩ := ht <;> unfold horizonObjective at * <;> linarith

end

end Unification.Anthro.States.Olson


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
