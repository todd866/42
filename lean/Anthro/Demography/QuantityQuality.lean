/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# The quantity–quality trade-off

Becker & Lewis (1973, *On the interaction between the quantity and quality of children*,
Journal of Political Economy 81, S279–S288 [verify]); Becker (1991, *A Treatise on the
Family*, ch. 5 [verify]).

## Model (DEFINITION)

Parents with income `I > 0` choose a number of children `n > 0` and a quality per child
`q > 0` (spending on each child's health, schooling, inheritance). Each child costs `p > 0`
plus `c > 0` per unit of quality, so the budget is `n (p + q c) = I`. The shadow price of an
extra child, `p + q c`, rises with quality: this interaction is Becker and Lewis's point.
Preferences are `α log n + β log q` with `0 < β < α`; the ratio `β / α` is the weight on, or
return to, child quality. Substituting the budget, parents maximise over `q > 0`

  `U q = α log (I / (p + q c)) + β log q`.

## Main results

* `qq_optimum` (PROVED): a maximiser is `q* = β p / ((α - β) c)`, giving
  `n* = I (α - β) / (α p) = (I / p)(1 - β/α)`. The proof is Jensen's inequality for `log`.
* `qq_budget` (PROVED): `n* (p + q* c) = I`.
* `nstar_strictAnti` (PROVED): the optimal number of children strictly falls as the weight on
  quality `β` rises (with `α` fixed); `qstar_strictMono`: optimal quality strictly rises.
* `nstar_deriv` (PROVED): exactly, `n*(β₂) - n*(β₁) = -(I / (α p)) (β₂ - β₁)`.

With these log preferences, `n*` does not depend on the price of quality `c`; that is an
artefact of the functional form, not a general result.

THESIS (not proved): the demographic transition. When returns to schooling and skill rise,
parents shift from more children to fewer, more costly ones, and fertility falls even as
income rises. The theorem is the comparative static of one stylised model.
-/

namespace Anthro.Demography.QuantityQuality

open Real

noncomputable section

/-- DEFINITION. Utility as a function of quality, with quantity set by the budget. -/
def U (α β I p c q : ℝ) : ℝ := α * log (I / (p + q * c)) + β * log q

/-- DEFINITION. Optimal quality. -/
def qstar (α β p c : ℝ) : ℝ := β * p / ((α - β) * c)

/-- DEFINITION. Optimal number of children. -/
def nstar (α β I p : ℝ) : ℝ := I * (α - β) / (α * p)

/-- PROVED. Jensen for `log` at the points `1` and `x`. -/
lemma log_jensen {w x : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx : 0 < x) :
    w * log x ≤ log (1 - w + w * x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hx)
    (sub_nonneg.mpr hw1) hw0 (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at h
  exact h

/-- PROVED. `q*` maximises `U` over all positive qualities. -/
theorem qq_optimum {α β I p c : ℝ} (hβ : 0 < β) (hαβ : β < α) (hI : 0 < I) (hp : 0 < p)
    (hc : 0 < c) : 0 < qstar α β p c ∧ ∀ q, 0 < q → U α β I p c q ≤ U α β I p c (qstar α β p c) := by
  have hα : 0 < α := hβ.trans hαβ
  have hd : 0 < α - β := sub_pos.mpr hαβ
  have hq0 : 0 < qstar α β p c := by unfold qstar; positivity
  refine ⟨hq0, fun q hq => ?_⟩
  set q₀ := qstar α β p c with hq₀
  set w := β / α
  set x := q / q₀
  have hx : 0 < x := div_pos hq hq0
  have hw0 : 0 ≤ w := (div_pos hβ hα).le
  have hw1 : w ≤ 1 := (div_le_one hα).mpr hαβ.le
  have hA : 0 < p + q₀ * c := by positivity
  have hB : 0 < p + q * c := by positivity
  -- the budget factorisation `p + q c = (p + q₀ c)(1 - w + w x)`
  have hfac : p + q * c = (p + q₀ * c) * (1 - w + w * x) := by
    simp only [hq₀, qstar, w, x]
    field_simp
    ring
  have hJ := log_jensen hw0 hw1 hx
  have hpos : 0 < 1 - w + w * x := by
    have := mul_pos hA (show (0:ℝ) < 1 - w + w * x from by
      rcases (eq_or_lt_of_le hw1) with h1 | h1
      · rw [h1]; linarith
      · nlinarith)
    exact (pos_of_mul_pos_right this hA.le)
  unfold U
  rw [log_div hI.ne' hB.ne', log_div hI.ne' hA.ne', hfac, log_mul hA.ne' hpos.ne']
  have hqx : q = q₀ * x := by simp only [x]; field_simp
  rw [hqx, log_mul hq0.ne' hx.ne']
  have : α * (w * log x) = β * log x := by simp only [w]; field_simp
  nlinarith

/-- PROVED. The optimum exhausts the budget: `n* (p + q* c) = I`. -/
theorem qq_budget {α β I p c : ℝ} (hβ : 0 < β) (hαβ : β < α) (hp : 0 < p) (hc : 0 < c) :
    nstar α β I p * (p + qstar α β p c * c) = I := by
  have hα : 0 < α := hβ.trans hαβ
  have hd : (α - β) ≠ 0 := (sub_pos.mpr hαβ).ne'
  unfold nstar qstar
  field_simp
  ring

/-- PROVED. Exact change in the optimal number of children with the weight on quality. -/
theorem nstar_deriv (α β₁ β₂ I p : ℝ) (hα : α ≠ 0) (hp : p ≠ 0) :
    nstar α β₂ I p - nstar α β₁ I p = -(I / (α * p)) * (β₂ - β₁) := by
  unfold nstar
  field_simp
  ring

/-- PROVED. The optimal number of children strictly falls as the weight on quality rises. -/
theorem nstar_strictAnti {α β₁ β₂ I p : ℝ} (hα : 0 < α) (hI : 0 < I) (hp : 0 < p)
    (hβ : β₁ < β₂) : nstar α β₂ I p < nstar α β₁ I p := by
  have h := nstar_deriv α β₁ β₂ I p hα.ne' hp.ne'
  have : 0 < I / (α * p) * (β₂ - β₁) := mul_pos (by positivity) (sub_pos.mpr hβ)
  linarith

/-- PROVED. Optimal quality strictly rises with the weight on quality (for `0 < β₁ < β₂ < α`). -/
theorem qstar_strictMono {α β₁ β₂ p c : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hβ₂ : β₂ < α)
    (hp : 0 < p) (hc : 0 < c) : qstar α β₁ p c < qstar α β₂ p c := by
  unfold qstar
  have h1 : 0 < α - β₁ := by linarith
  have h2 : 0 < α - β₂ := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : β₁ * (α - β₂) < β₂ * (α - β₁) := by nlinarith
  have hpc : 0 < p * c * p := by positivity
  nlinarith [mul_lt_mul_of_pos_right this hpc]

end

end Anthro.Demography.QuantityQuality
