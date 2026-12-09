/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Lockin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Asymmetric trust: lost fast, regained slowly

In the linear model (DEFINITION) a person's standing with the people who deal with them falls by
`ρL` after a bad act and rises by `ρR` after a good act, with `ρL > ρR > 0`. Standing is held by
the people who observe the acts; it is not a property of an institution.

* `undo_iff`, `undo_count` (PROVED): after one bad act, `m` good acts restore the original
  standing iff `m·ρR ≥ ρL`; the least such whole number is `⌈ρL/ρR⌉`, and the exact real ratio is
  `ρL/ρR`.
* `expected_undo_iff` (ILLUSTRATION, unfolding): if each later act is good with probability `π`,
  expected standing after one bad act and `m` further acts is back at the original level iff
  `m·(πρR - (1 - π)ρL) ≥ ρL`. Linearity of expectation is built into the definition
  `expectedStanding`; nothing about the random walk's hitting time is proved.
* `breakeven_share` (PROVED): expected standing does not fall iff the share of good acts is at
  least `π* = ρL/(ρL + ρR)`, which exceeds `1/2` iff `ρL > ρR` (`breakeven_gt_half_iff`).
* `hysteresis_band` (ILLUSTRATION, a restatement of `Lockin.two_regimes_iff_rate` as an interval),
  `hysteresis_width` (PROVED): in the reputation lock-in model
  (`FortyTwo.Law.Enforcement.Lockin`), with per-period reach `ρL` for losing a fair name and `ρR`
  for shedding a fighter's name (NAMED PREMISE: these belief-updating rates are identified with
  the per-act trust increments above), both regimes are stable exactly for discounts `D` in
  `[δρR·G/(1 - δ), δρL·G/(1 - δ)]`, an interval of length `δ(ρL - ρR)G/(1 - δ)`, which equals
  `δρR·G·(ρL/ρR - 1)/(1 - δ)`: at fixed `ρR`, the width of the hysteresis band is proportional to
  the undo ratio minus one, and vanishes when trust is lost and regained at the same rate.

Reading (THESIS): asymmetry in how fast trust is lost and regained is enough on its own to make a
bad reputation sticky; no change in the person's later conduct is needed to explain why it lasts.
-/

namespace FortyTwo.Law.Enforcement.Trust

open MeasureTheory Set

/-- **DEFINITION. Linear standing.** Starting from `τ₀`, after `bad` bad acts and `good` good
acts in any order. -/
def standing (τ₀ ρL ρR : ℝ) (bad good : ℕ) : ℝ := τ₀ - bad * ρL + good * ρR

/-- **PROVED. Undoing one bad act.** With `ρR > 0`, `m` good acts after one bad act restore the
original standing iff `ρL ≤ m·ρR`, i.e. iff `ρL/ρR ≤ m`. -/
theorem undo_iff {τ₀ ρL ρR : ℝ} (hR : 0 < ρR) (m : ℕ) :
    τ₀ ≤ standing τ₀ ρL ρR 1 m ↔ ρL / ρR ≤ m := by
  unfold standing
  rw [div_le_iff₀ hR]
  constructor <;> intro h <;> push_cast at * <;> linarith

/-- **PROVED. The least number of good acts** that undoes one bad act is `⌈ρL/ρR⌉`. -/
theorem undo_count {τ₀ ρL ρR : ℝ} (hR : 0 < ρR) (m : ℕ) :
    τ₀ ≤ standing τ₀ ρL ρR 1 m ↔ ⌈ρL / ρR⌉₊ ≤ m := by
  rw [undo_iff hR, Nat.ceil_le]

/-- **PROVED. With an asymmetry, one good act never undoes one bad act**: if `ρR < ρL` then
`⌈ρL/ρR⌉ ≥ 2`. -/
theorem undo_needs_two {ρL ρR : ℝ} (hR : 0 < ρR) (h : ρR < ρL) : 2 ≤ ⌈ρL / ρR⌉₊ := by
  have : 1 < ρL / ρR := by rw [lt_div_iff₀ hR]; linarith
  have h1 : 1 < ⌈ρL / ρR⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast this)
  omega

/-- **DEFINITION. Expected standing** after one bad act and `m` further acts, each good with
probability `π`. The formula builds in linearity of expectation (the order and correlation of the
acts do not matter); it is the definition, not a theorem about a random process. -/
def expectedStanding (τ₀ ρL ρR π : ℝ) (m : ℕ) : ℝ :=
  τ₀ - ρL + m * (π * ρR - (1 - π) * ρL)

/-- **ILLUSTRATION (unfolding). Expected recovery.** Expected standing is back at `τ₀` iff
`ρL ≤ m·(πρR - (1 - π)ρL)`. At `π = 1` this is `ρL ≤ m·ρR`. -/
theorem expected_undo_iff {τ₀ ρL ρR π : ℝ} (m : ℕ) :
    τ₀ ≤ expectedStanding τ₀ ρL ρR π m ↔ ρL ≤ m * (π * ρR - (1 - π) * ρL) := by
  unfold expectedStanding; constructor <;> intro h <;> linarith

/-- **ILLUSTRATION (algebra). Agreement with the deterministic count at `π = 1`.** -/
theorem expected_undo_certain {τ₀ ρL ρR : ℝ} (m : ℕ) :
    expectedStanding τ₀ ρL ρR 1 m = standing τ₀ ρL ρR 1 m := by
  unfold expectedStanding standing; push_cast; ring

/-- **PROVED. The break-even share of good acts.** With `ρL + ρR > 0`, the expected drift
`πρR - (1 - π)ρL` is nonnegative iff `π ≥ ρL/(ρL + ρR)`. -/
theorem breakeven_share {ρL ρR π : ℝ} (h : 0 < ρL + ρR) :
    0 ≤ π * ρR - (1 - π) * ρL ↔ ρL / (ρL + ρR) ≤ π := by
  rw [div_le_iff₀ h]; constructor <;> intro h' <;> linarith

/-- **PROVED. Asymmetry raises the bar above one half.** With `ρL, ρR > 0`,
`ρL/(ρL + ρR) > 1/2` iff `ρL > ρR`. -/
theorem breakeven_gt_half_iff {ρL ρR : ℝ} (hL : 0 < ρL) (hR : 0 < ρR) :
    1 / 2 < ρL / (ρL + ρR) ↔ ρR < ρL := by
  rw [lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

open FortyTwo.Law.Enforcement.Lockin in
/-- **ILLUSTRATION (restates `Lockin.two_regimes_iff_rate`). The hysteresis band.** In the reputation lock-in model with gross advantage
`G = πN - πF`, rates `ρL, ρR ∈ [0, 1]` and `0 ≤ δ < 1`, both the fair and the fighter regime are
stable iff `δρR·G/(1 - δ) ≤ D ≤ δρL·G/(1 - δ)`. -/
theorem hysteresis_band {πN πF D ρL ρR δ : ℝ} (hL0 : 0 ≤ ρL) (hL1 : ρL ≤ 1) (hR0 : 0 ≤ ρR)
    (hR1 : ρR ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (¬ dval δ (fun _ => πN) < dval δ (switchRate πF πN (-D) ρL) ∧
        ¬ dval δ (fun _ => πF) < dval δ (switchRate πN πF D ρR)) ↔
      D ∈ Icc (δ * ρR * (πN - πF) / (1 - δ)) (δ * ρL * (πN - πF) / (1 - δ)) := by
  have h1 : 0 < 1 - δ := by linarith
  rw [two_regimes_iff_rate hL0 hL1 hR0 hR1 hδ0 hδ1, mem_Icc, div_le_iff₀ h1, le_div_iff₀ h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **PROVED. The width of the hysteresis band.** For `ρR ≤ ρL` and `0 ≤ δ < 1` its length is
`δ(ρL - ρR)G/(1 - δ)`, which with `ρR > 0` equals `δρR·G·(ρL/ρR - 1)/(1 - δ)`. -/
theorem hysteresis_width {G ρL ρR δ : ℝ} (hG : 0 ≤ G) (hRL : ρR ≤ ρL) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    (volume (Icc (δ * ρR * G / (1 - δ)) (δ * ρL * G / (1 - δ)))).toReal =
      δ * (ρL - ρR) * G / (1 - δ) := by
  have h1 : 0 < 1 - δ := by linarith
  rw [Real.volume_Icc, ENNReal.toReal_ofReal]
  · ring
  · rw [← sub_div]
    apply div_nonneg _ h1.le
    have : δ * ρL * G - δ * ρR * G = δ * (ρL - ρR) * G := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg hδ0 (by linarith)) hG

/-- **ILLUSTRATION (algebra). The width in terms of the undo ratio.** With `ρR > 0`,
`δ(ρL - ρR)G/(1 - δ) = δρR·G·(ρL/ρR - 1)/(1 - δ)`. -/
theorem width_undo_ratio {G ρL ρR δ : ℝ} (hR : 0 < ρR) :
    δ * (ρL - ρR) * G / (1 - δ) = δ * ρR * G * (ρL / ρR - 1) / (1 - δ) := by
  field_simp

/-- **PROVED. No asymmetry, no band.** For `G > 0` and `0 < δ < 1` the width is positive iff
`ρR < ρL`. -/
theorem width_pos_iff {G ρL ρR δ : ℝ} (hG : 0 < G) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < δ * (ρL - ρR) * G / (1 - δ) ↔ ρR < ρL := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_pos_iff_of_pos_right h1]
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    have : δ * (ρL - ρR) * G ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hδ0.le (by linarith)) hG.le
    linarith
  · intro h
    exact mul_pos (mul_pos hδ0 (by linarith)) hG

end FortyTwo.Law.Enforcement.Trust
