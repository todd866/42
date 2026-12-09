/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mismatch: a reserve set-point tuned to scarcity, stylised

Hales & Barker (1992, *Type 2 (non-insulin-dependent) diabetes mellitus: the thrifty phenotype
hypothesis*, Diabetologia 35, 595–601 [verify]); Neel (1962, *Diabetes mellitus: a "thrifty"
genotype rendered detrimental by "progress"?*, American Journal of Human Genetics 14, 353–362
[verify]); Gluckman & Hanson (2006, *Mismatch: Why Our World No Longer Fits Our Bodies*, Oxford
University Press [verify]).

## Model (DEFINITION)

A person regulates an energy reserve to a set-point `θ`. The reserve needed to come through
lean periods, `X`, is uniform on `[μ − w, μ + w]` (`w > 0`). Each unit of shortfall
(`X > θ`) costs `a > 0`; each unit of surplus carried (`X < θ`) costs `b > 0` (the metabolic
cost of storage). The stated asymmetry is `a ≥ b`: going short costs at least as much as
carrying extra.
The expected loss at set-point `θ` is

  `ℓ(θ) = (1/(2w)) · ∫_{μ−w}^{μ+w} (a · max (x − θ) 0 + b · max (θ − x) 0) dx`.

The results below concern set-points inside the support `[μ − w, μ + w]`.

An environment of scarcity has a higher `μ` (longer, deeper lean periods) than a modern
environment of abundance.

## Main results

* `loss_eq` (PROVED): for `θ` in the support,
  `ℓ(θ) = (a (μ + w − θ)² + b (θ − μ + w)²) / (4w)`.
* `loss_sub` (PROVED): for `θ` in the support, `ℓ(θ) − ℓ(θ*) = (a + b)(θ − θ*)² / (4w)` with
  `θ* = μ + w (a − b)/(a + b)`, so `θ*` is the unique optimum over the support
  (`thetaStar_mem`, `loss_min`).
* `gap_eq` (ILLUSTRATION): `θ*_anc − θ*_mod = (μ_anc − μ_mod) + (w_anc − w_mod)(a − b)/(a + b)`;
  for a pure shift of the food distribution by `Δ`, the gap is exactly `Δ`.
* `ancestral_exceeds` (PROVED): if `a ≥ b`, `μ_anc ≥ μ_mod` and `w_anc ≥ w_mod`, with
  `μ_anc > μ_mod`, the ancestral optimum is strictly above the modern one.
* `mismatch_cost` (PROVED): if the ancestral set-point lies inside the modern support,
  keeping it in the modern environment costs exactly `(a + b)·gap² / (4 w_mod)` more than the
  modern optimum. Beyond the support the extra cost grows linearly, not quadratically.
-/

namespace Anthro.Medicine.Mismatch

open intervalIntegral Set

noncomputable section

/-- DEFINITION. Expected loss at set-point `θ` when the needed reserve is uniform on
`[μ − w, μ + w]`. -/
def loss (a b μ w θ : ℝ) : ℝ :=
  (1 / (2 * w)) * ∫ x in μ - w..μ + w, (a * max (x - θ) 0 + b * max (θ - x) 0)

/-- DEFINITION. The optimal set-point `θ* = μ + w (a − b)/(a + b)`. -/
def thetaStar (a b μ w : ℝ) : ℝ := μ + w * (a - b) / (a + b)

/-- PROVED (helper). `∫_θ^u a (x − θ) dx = a (u − θ)²/2`. -/
lemma int_short (a θ u : ℝ) : ∫ x in θ..u, a * (x - θ) = a * (u - θ) ^ 2 / 2 := by
  rw [integral_const_mul, integral_comp_sub_right (fun x => x) θ, integral_id]
  ring

/-- PROVED (helper). `∫_l^θ b (θ − x) dx = b (θ − l)²/2`. -/
lemma int_surplus (b l θ : ℝ) : ∫ x in l..θ, b * (θ - x) = b * (θ - l) ^ 2 / 2 := by
  rw [integral_const_mul, integral_comp_sub_left (fun x => x) θ, integral_id]
  ring

/-- PROVED. Closed form for `θ` in the support:
`ℓ(θ) = (a (μ + w − θ)² + b (θ − μ + w)²)/(4w)`. -/
theorem loss_eq {w : ℝ} (hw : 0 < w) (a b μ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (μ - w) (μ + w)) :
    loss a b μ w θ = (a * (μ + w - θ) ^ 2 + b * (θ - μ + w) ^ 2) / (4 * w) := by
  unfold loss
  have hc : Continuous fun x : ℝ => a * max (x - θ) 0 + b * max (θ - x) 0 := by fun_prop
  rw [← integral_add_adjacent_intervals (b := θ) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in μ - w..θ, (a * max (x - θ) 0 + b * max (θ - x) 0) =
      ∫ x in μ - w..θ, b * (θ - x) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hθ.1] at hx
    rw [max_eq_right (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]; ring
  have e2 : ∫ x in θ..μ + w, (a * max (x - θ) 0 + b * max (θ - x) 0) =
      ∫ x in θ..μ + w, a * (x - θ) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hθ.2] at hx
    rw [max_eq_left (by linarith [hx.1]), max_eq_right (by linarith [hx.1])]; ring
  rw [e1, e2, int_short, int_surplus]
  field_simp
  ring

/-- PROVED. The optimum lies strictly inside the support `[μ − w, μ + w]`. -/
theorem thetaStar_mem {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (μ : ℝ) :
    μ - w < thetaStar a b μ w ∧ thetaStar a b μ w < μ + w := by
  unfold thetaStar
  have hab : 0 < a + b := by positivity
  have h1 : -w < w * (a - b) / (a + b) := by rw [lt_div_iff₀ hab]; nlinarith
  have h2 : w * (a - b) / (a + b) < w := by rw [div_lt_iff₀ hab]; nlinarith
  constructor <;> linarith

/-- PROVED. For `θ` in the support, `ℓ(θ) − ℓ(θ*) = (a + b)(θ − θ*)²/(4w)`. -/
theorem loss_sub {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (μ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (μ - w) (μ + w)) :
    loss a b μ w θ - loss a b μ w (thetaStar a b μ w) =
      (a + b) * (θ - thetaStar a b μ w) ^ 2 / (4 * w) := by
  have hm := thetaStar_mem ha hb hw μ
  rw [loss_eq hw a b μ hθ, loss_eq hw a b μ ⟨hm.1.le, hm.2.le⟩]
  unfold thetaStar
  have : a + b ≠ 0 := by positivity
  field_simp
  ring

/-- PROVED. Over the support, `θ*` minimises the expected loss strictly:
`ℓ(θ*) < ℓ(θ)` for `θ ≠ θ*`. -/
theorem loss_min {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (μ : ℝ) {θ : ℝ}
    (hθm : θ ∈ Icc (μ - w) (μ + w)) (hθ : θ ≠ thetaStar a b μ w) :
    loss a b μ w (thetaStar a b μ w) < loss a b μ w θ := by
  have h := loss_sub ha hb hw μ hθm
  have : 0 < (a + b) * (θ - thetaStar a b μ w) ^ 2 / (4 * w) := by
    have : 0 < (θ - thetaStar a b μ w) ^ 2 := by
      have := sub_ne_zero.mpr hθ; positivity
    positivity
  linarith

/-- ILLUSTRATION (rearrangement). The gap between the ancestral and modern optima. -/
theorem gap_eq (a b μa wa μm wm : ℝ) :
    thetaStar a b μa wa - thetaStar a b μm wm = (μa - μm) + (wa - wm) * (a - b) / (a + b) := by
  unfold thetaStar; ring

/-- PROVED. With `a ≥ b` (shortfall at least as costly as surplus), a scarcer ancestral
environment (`μ_anc > μ_mod`, `w_anc ≥ w_mod`) has a strictly higher optimal set-point. -/
theorem ancestral_exceeds {a b μa wa μm wm : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a)
    (hμ : μm < μa) (hw : wm ≤ wa) : thetaStar a b μm wm < thetaStar a b μa wa := by
  have h := gap_eq a b μa wa μm wm
  have : 0 ≤ (wa - wm) * (a - b) / (a + b) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- PROVED. If the ancestral set-point lies inside the modern support, keeping it in the
modern environment costs exactly `(a + b)·gap²/(4 w_mod)` more than the modern optimum. -/
theorem mismatch_cost {a b μa wa μm wm : ℝ} (ha : 0 < a) (hb : 0 < b) (hwm : 0 < wm)
    (hin : thetaStar a b μa wa ∈ Icc (μm - wm) (μm + wm)) :
    loss a b μm wm (thetaStar a b μa wa) - loss a b μm wm (thetaStar a b μm wm) =
      (a + b) * (thetaStar a b μa wa - thetaStar a b μm wm) ^ 2 / (4 * wm) :=
  loss_sub ha hb hwm μm hin

end

end Anthro.Medicine.Mismatch
