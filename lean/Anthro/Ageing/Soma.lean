/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

/-!
# The disposable soma, stylised (Kirkwood 1977)

Kirkwood (1977, *Evolution of ageing*, Nature 270, 301–304 [verify]); Kirkwood & Rose (1991,
*Evolution of senescence: late survival sacrificed for reproduction*, Philosophical
Transactions of the Royal Society B 332, 15–24 [verify]).

## Model (DEFINITION)

A person puts a fraction `m ∈ [0, 1]` of energy into maintenance and repair and `1 − m` into
reproduction, which proceeds at rate `1 − m` while alive. Death comes at a constant hazard
`μ + d(m)`: extrinsic mortality `μ ≥ 0` (accidents, predation by other people, disease the
body cannot repair) plus intrinsic damage `d(m) ≥ 0`. Expected lifespan is `1 / (μ + d(m))`,
and lifetime reproduction is

`F(m) = (1 − m) / (μ + d(m))`.

A *repair level* `m₀ ∈ (0, 1]` is one at which intrinsic damage vanishes: `d(m) = 0` for
`m₀ ≤ m ≤ 1`. An optimum is a maximiser of `F` on `[0, 1]`.

## Main results

* `exists_optimal` (PROVED): if `d` is continuous and `μ + d > 0` on `[0, 1]`, an optimum
  exists.
* `optimal_lt_one` (PROVED): every optimum has `m* < 1`. This holds even with `μ = 0`, simply
  because full maintenance leaves nothing for reproduction; it is the weak form.
* `optimal_lt_repair` (PROVED): with extrinsic mortality `μ > 0` and `d` differentiable at
  the repair level with slope `d′(m₀)`, if `−d′(m₀)(1 − m₀) < μ` then every optimum has
  `m* < m₀`: repair stops short of the level that would remove intrinsic damage. When
  `d′(m₀) = 0` (damage fades smoothly) the condition is exactly `μ > 0`.
* `optimal_antitone` (PROVED): if `μ_L < μ_H`, every optimum under `μ_H` is at most every
  optimum under `μ_L`: investment in repair does not fall as extrinsic mortality falls.
  Only `μ + d > 0` is used; the shape of `d` does not enter.
-/

namespace Anthro.Ageing.Soma

open Set Filter Topology

noncomputable section

/-- DEFINITION. Lifetime reproduction `(1 − m) / (μ + d(m))`. -/
def fit (μ : ℝ) (d : ℝ → ℝ) (m : ℝ) : ℝ := (1 - m) / (μ + d m)

/-- DEFINITION. `m` maximises `fit` on `[0, 1]`. -/
def IsOpt (μ : ℝ) (d : ℝ → ℝ) (m : ℝ) : Prop :=
  m ∈ Icc (0 : ℝ) 1 ∧ ∀ m' ∈ Icc (0 : ℝ) 1, fit μ d m' ≤ fit μ d m

/-- PROVED. An optimum exists when `d` is continuous and `μ + d > 0` on `[0, 1]`. -/
theorem exists_optimal {μ : ℝ} {d : ℝ → ℝ} (hd : ContinuousOn d (Icc 0 1))
    (hpos : ∀ m ∈ Icc (0 : ℝ) 1, 0 < μ + d m) : ∃ m, IsOpt μ d m := by
  have hc : ContinuousOn (fit μ d) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add hd)
      fun x hx => (hpos x hx).ne'
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨m, hm, fun m' hm' => hmax hm'⟩

/-- PROVED. Every optimum has `m* < 1` (the weak form, true even when `μ = 0`). -/
theorem optimal_lt_one {μ : ℝ} {d : ℝ → ℝ} (hpos : 0 < μ + d 0) {m : ℝ}
    (h : IsOpt μ d m) : m < 1 := by
  rcases h.1.2.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have h0 := h.2 0 ⟨le_rfl, zero_le_one⟩
    rw [heq] at h0
    unfold fit at h0
    rw [sub_self, zero_div, sub_zero] at h0
    linarith [one_div_pos.mpr hpos]

/-- PROVED. With extrinsic mortality `μ > 0`, a repair level `m₀ ∈ (0, 1]` (`d = 0` on
`[m₀, 1]`), `d` differentiable at `m₀` with slope `d′`, and
`−d′(1 − m₀) < μ`, every optimum has `m* < m₀`. -/
theorem optimal_lt_repair {μ : ℝ} {d : ℝ → ℝ} {m₀ d' : ℝ} (hμ : 0 < μ) (hm₀ : 0 < m₀)
    (hm₀1 : m₀ ≤ 1)
    (hrep : ∀ m, m₀ ≤ m → m ≤ 1 → d m = 0) (hderiv : HasDerivAt d d' m₀)
    (hslope : -(d' * (1 - m₀)) < μ) {m : ℝ} (h : IsOpt μ d m) : m < m₀ := by
  by_contra hc
  push Not at hc
  have hm₀I : m₀ ∈ Icc (0 : ℝ) 1 := ⟨hm₀.le, hm₀1⟩
  have hdm₀ : d m₀ = 0 := hrep m₀ le_rfl hm₀1
  rcases hc.lt_or_eq with hlt | heq
  · -- beyond the repair level: same zero damage, less reproduction
    have h1 := h.2 m₀ hm₀I
    unfold fit at h1
    rw [hdm₀, hrep m hlt.le h.1.2, add_zero, div_le_div_iff_of_pos_right hμ] at h1
    linarith
  · -- at the repair level: the derivative of `fit` is negative, so slightly less repair pays
    subst heq
    have hnum : HasDerivAt (fun x : ℝ => 1 - x) (-1) m₀ := by
      simpa using (hasDerivAt_id m₀).const_sub (1 : ℝ)
    have hden : HasDerivAt (fun x => μ + d x) (0 + d') m₀ :=
      (hasDerivAt_const m₀ μ).add hderiv
    have hF : HasDerivAt (fit μ d)
        (((-1) * (μ + d m₀) - (1 - m₀) * (0 + d')) / (μ + d m₀) ^ 2) m₀ :=
      hnum.div hden (by rw [hdm₀, add_zero]; exact hμ.ne')
    have hneg : ((-1) * (μ + d m₀) - (1 - m₀) * (0 + d')) / (μ + d m₀) ^ 2 < 0 := by
      rw [hdm₀, add_zero, zero_add]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hev := hF.tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)
    have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), -m₀ < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hm₀))
    obtain ⟨t, h1, h2, h3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have ht : t < 0 := h3
    have hI : m₀ + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hle := h.2 (m₀ + t) hI
    simp only [smul_eq_mul] at h1
    have : 0 < fit μ d (m₀ + t) - fit μ d m₀ := by
      by_contra hc'
      push Not at hc'
      have := mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr ht).le hc'
      linarith
    linarith

/-- PROVED. If `μ_L < μ_H` and `μ_L + d > 0` on `[0, 1]`, every optimum under `μ_H` is at most
every optimum under `μ_L`. -/
theorem optimal_antitone {μL μH : ℝ} {d : ℝ → ℝ} (hμ : μL < μH)
    (hpos : ∀ m ∈ Icc (0 : ℝ) 1, 0 < μL + d m) {mL mH : ℝ} (hL : IsOpt μL d mL)
    (hH : IsOpt μH d mH) : mH ≤ mL := by
  by_contra hc
  push Not at hc
  have pL := hpos mL hL.1
  have pH := hpos mH hH.1
  have pL' : 0 < μH + d mL := by linarith
  have pH' : 0 < μH + d mH := by linarith
  have h1 := hH.2 mL hL.1
  have h2 := hL.2 mH hH.1
  unfold fit at h1 h2
  rw [div_le_div_iff₀ pL' pH'] at h1
  rw [div_le_div_iff₀ pH pL] at h2
  nlinarith

end

end Anthro.Ageing.Soma
