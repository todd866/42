/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The disposable soma, stylised (Kirkwood 1977)

Kirkwood (1977, *Evolution of ageing*, Nature 270, 301–304 [verify]); Kirkwood & Rose (1991,
*Evolution of senescence: late survival sacrificed for reproduction*, Philosophical
Transactions of the Royal Society B 332, 15–24 [verify]).

## Model (DEFINITION)

A person puts a fraction `m ∈ [0, 1]` of energy into maintenance and repair and `1 − m` into
reproduction, which proceeds at rate `1 − m` while alive. Death comes at a constant hazard
`μ + d(m)`: extrinsic mortality `μ ≥ 0` (accidents, violence, disease the body
cannot repair) plus intrinsic damage `d(m) ≥ 0`. Expected lifespan is `1 / (μ + d(m))`,
and lifetime reproduction is

`F(m) = (1 − m) / (μ + d(m))`.

A *repair level* `m₀ ∈ (0, 1]` is one at which intrinsic damage vanishes: `d(m) = 0` for
`m₀ ≤ m ≤ 1`. An optimum is a maximiser of `F` on `[0, 1]`.

## Main results

* `exists_optimal` (PROVED): if `d` is continuous and `μ + d > 0` on `[0, 1]`, an optimum
  exists.
* `optimal_lt_one` (PROVED): every optimum has `m* < 1`. This holds even with `μ = 0`, simply
  because full maintenance leaves nothing for reproduction; it is the weak form.
* `optimal_lt_repair` (PROVED): with extrinsic mortality `μ > 0` and `d` having left
  derivative `d′` at the repair level, if `−d′ · (1 − m₀) < μ` then every optimum has `m* < m₀`:
  repair stops short of the level that would remove intrinsic damage. Damage may meet zero
  at a kink (`d′ < 0`), and then the condition is a real restriction; when it fades smoothly
  (`d′ = 0`) the condition is exactly `μ > 0`.
* `optimal_antitone` (PROVED): if `μ_L < μ_H`, every optimum under `μ_H` is at most every
  optimum under `μ_L`: investment in repair does not fall as extrinsic mortality falls.
  Only `μ + d > 0` is used; the shape of `d` does not enter.
* `optimal_strictAnti` (PROVED): if the optimum under `μ_L` is interior and `d` is
  differentiable there, the optimum under `μ_H` is strictly lower (via the first-order
  condition `foc`).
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
`[m₀, 1]`), `d` with left derivative `d′` at `m₀`, and `−d′ · (1 − m₀) < μ`, every optimum has
`m* < m₀`. -/
theorem optimal_lt_repair {μ : ℝ} {d : ℝ → ℝ} {m₀ d' : ℝ} (hμ : 0 < μ) (hm₀ : 0 < m₀)
    (hm₀1 : m₀ ≤ 1) (hrep : ∀ m, m₀ ≤ m → m ≤ 1 → d m = 0)
    (hderiv : HasDerivWithinAt d d' (Iic m₀) m₀)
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
  · -- at the repair level: the left derivative of `fit` is negative, so less repair pays
    subst heq
    have hnum : HasDerivWithinAt (fun x : ℝ => 1 - x) (-1) (Iic m₀) m₀ := by
      simpa using ((hasDerivAt_id m₀).const_sub (1 : ℝ)).hasDerivWithinAt
    have hden : HasDerivWithinAt (fun x => μ + d x) (0 + d') (Iic m₀) m₀ :=
      (hasDerivWithinAt_const m₀ _ μ).add hderiv
    have hF : HasDerivWithinAt (fit μ d)
        (((-1) * (μ + d m₀) - (1 - m₀) * (0 + d')) / (μ + d m₀) ^ 2) (Iic m₀) m₀ :=
      hnum.div hden (by rw [hdm₀, add_zero]; exact hμ.ne')
    have hneg : ((-1) * (μ + d m₀) - (1 - m₀) * (0 + d')) / (μ + d m₀) ^ 2 < 0 := by
      rw [hdm₀, add_zero, zero_add]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hF
    rw [Iic_sdiff_right] at ht
    have hev := ht.eventually (Iio_mem_nhds hneg)
    have hev2 : ∀ᶠ y in 𝓝[<] m₀, 0 < y := nhdsWithin_le_nhds (Ioi_mem_nhds hm₀)
    obtain ⟨y, h1, h2, h3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have hy : y < m₀ := h3
    have hle := h.2 y ⟨h2.le, by linarith⟩
    simp only [slope_def_field] at h1
    have hd : y - m₀ < 0 := by linarith
    have : 0 < fit μ d y - fit μ d m₀ := by
      by_contra hc'
      push Not at hc'
      have := div_nonneg_of_nonpos hc' hd.le
      linarith
    linarith

/-- PROVED (helper). First-order condition at an interior optimum where `d` is
differentiable: `μ + d(m) + (1 − m) d′(m) = 0`. -/
theorem foc {μ : ℝ} {d : ℝ → ℝ} {m d' : ℝ} (h : IsOpt μ d m) (hint : m ∈ Ioo (0 : ℝ) 1)
    (hderiv : HasDerivAt d d' m) (hpos : 0 < μ + d m) : μ + d m + (1 - m) * d' = 0 := by
  have hnum : HasDerivAt (fun x : ℝ => 1 - x) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub (1 : ℝ)
  have hF : HasDerivAt (fit μ d)
      (((-1) * (μ + d m) - (1 - m) * (0 + d')) / (μ + d m) ^ 2) m :=
    hnum.div ((hasDerivAt_const m μ).add hderiv) hpos.ne'
  have hmax : IsLocalMax (fit μ d) m :=
    (isMaxOn_iff.mpr h.2).isLocalMax (Icc_mem_nhds hint.1 hint.2)
  have h0 := IsLocalMax.hasDerivAt_eq_zero hmax hF
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exfalso; exact (pow_pos hpos 2).ne' h0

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


/-- PROVED. Strict form: if in addition the optimum under `μ_L` is interior and `d` is
differentiable there, every optimum under `μ_H` lies strictly below it. -/
theorem optimal_strictAnti {μL μH : ℝ} {d : ℝ → ℝ} (hμ : μL < μH)
    (hpos : ∀ m ∈ Icc (0 : ℝ) 1, 0 < μL + d m) {mL mH dL : ℝ} (hL : IsOpt μL d mL)
    (hH : IsOpt μH d mH) (hint : mL ∈ Ioo (0 : ℝ) 1) (hderiv : HasDerivAt d dL mL) :
    mH < mL := by
  rcases (optimal_antitone hμ hpos hL hH).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have pL := hpos mL hL.1
    have e1 := foc hL hint hderiv pL
    rw [← heq] at hint hderiv pL e1
    have e2 := foc hH hint hderiv (by linarith)
    linarith

end

end Anthro.Ageing.Soma
