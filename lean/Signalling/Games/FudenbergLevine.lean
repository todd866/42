/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum

set_option linter.unusedSectionVars false

/-!
# The Fudenberg–Levine reputation bound

A long-run player faces a sequence of short-run opponents. With prior probability `μ₀ > 0` it is
a commitment type that always plays the Stackelberg action `a*`. Follow any history along which
`a*` is played in every period. In period `t` let `r t ∈ [0, 1]` be the probability with which
the normal type plays `a*`, `μ t` the opponents' belief in the commitment type, and
`q t = μ t + (1 − μ t) r t` their predicted probability of `a*`. Bayes' rule after seeing `a*` gives
`μ (t+1) = μ t / q t` (`post`).

* `post_mem`: beliefs stay in `(0, 1]`.
* `prior_le_prod`: `μ₀ ≤ ∏_{t<T} q t`, since the belief can only grow by the factor `1/q t` and
  never exceeds `1`.
* `count_bound` (the counting lemma): the number of periods before `T`, for every `T`, in which
  the opponents' prediction of `a*` is at most `1 − ε` is at most `log μ₀ / log (1 − ε)`, a bound
  that depends only on the prior and `ε`.
* `payoff_bound`: if in every other period the opponent's reply gives the long-run player at least
  `v` (`StackelbergPremise`, a NAMED PREMISE: for small `ε`, a prediction within `ε` of `a*`
  makes the opponent's reply worth at least `v` to the long-run player), and every period gives
  at least `m ≤ v`, then the normalised discounted payoff of playing `a*` over `T` periods is at
  least `(1 − δ^T) v − (1 − δ) L (v − m)`, `L = log μ₀ / log (1 − ε)`.
* `bound_tendsto_T`, `bound_tendsto_delta`: that bound tends to `v − (1 − δ) L (v − m)` as
  `T → ∞`, and this tends to `v` as `δ → 1`: a patient player with a small prior on the
  commitment type is guaranteed nearly `v`. Reading `v` as the Stackelberg payoff is THESIS
  (`StackelbergReply` takes `v = u₁ a* b*` without showing it is that payoff).

## References
* D. Fudenberg & D. K. Levine, *Reputation and equilibrium selection in games with a patient
  player*, Econometrica 57 (1989), 759–778.
-/

open Finset Filter Topology

namespace Unification.Signalling.GameTheory.FudenbergLevine

noncomputable section

/-- DEFINITION. Predicted probability of `a*` given belief `μ` and the normal type's probability
`r`. -/
def pred (μ r : ℝ) : ℝ := μ + (1 - μ) * r

/-- DEFINITION. Beliefs along a history on which `a*` is always played. -/
def post (μ₀ : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => μ₀
  | t + 1 => post μ₀ r t / pred (post μ₀ r t) (r t)

variable {μ₀ : ℝ} {r : ℕ → ℝ}

theorem pred_ge {μ s : ℝ} (hμ1 : μ ≤ 1) (hs : 0 ≤ s) : μ ≤ pred μ s := by
  unfold pred; nlinarith

theorem pred_le_one {μ s : ℝ} (hμ1 : μ ≤ 1) (hs1 : s ≤ 1) : pred μ s ≤ 1 := by
  unfold pred; nlinarith

/-- PROVED. Beliefs stay in `(0, 1]`. -/
theorem post_mem (hμ0 : 0 < μ₀) (hμ1 : μ₀ ≤ 1) (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) :
    ∀ t, 0 < post μ₀ r t ∧ post μ₀ r t ≤ 1 := by
  intro t
  induction t with
  | zero => exact ⟨hμ0, hμ1⟩
  | succ t ih =>
    have hq := pred_ge ih.2 (hr t).1
    have hqpos : 0 < pred (post μ₀ r t) (r t) := lt_of_lt_of_le ih.1 hq
    refine ⟨div_pos ih.1 hqpos, ?_⟩
    simp only [post]
    rw [div_le_one hqpos]; exact hq

/-- PROVED. The prior is at most the product of the predictions. -/
theorem prior_le_prod (hμ0 : 0 < μ₀) (hμ1 : μ₀ ≤ 1) (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (T : ℕ) :
    μ₀ ≤ ∏ t ∈ range T, pred (post μ₀ r t) (r t) := by
  have hprod : ∀ T, post μ₀ r T * ∏ t ∈ range T, pred (post μ₀ r t) (r t) = μ₀ := by
    intro T
    induction T with
    | zero => simp [post]
    | succ T ih =>
      have hq : 0 < pred (post μ₀ r T) (r T) :=
        lt_of_lt_of_le (post_mem hμ0 hμ1 hr T).1 (pred_ge (post_mem hμ0 hμ1 hr T).2 (hr T).1)
      rw [prod_range_succ, show post μ₀ r (T + 1) = post μ₀ r T / pred (post μ₀ r T) (r T) from rfl]
      calc post μ₀ r T / pred (post μ₀ r T) (r T) *
            ((∏ t ∈ range T, pred (post μ₀ r t) (r t)) * pred (post μ₀ r T) (r T))
          = post μ₀ r T * ∏ t ∈ range T, pred (post μ₀ r t) (r t) := by field_simp
        _ = μ₀ := ih
  have h := hprod T
  have hle := (post_mem hμ0 hμ1 hr T).2
  have hnn : 0 ≤ ∏ t ∈ range T, pred (post μ₀ r t) (r t) :=
    prod_nonneg fun t _ => le_trans (post_mem hμ0 hμ1 hr t).1.le
      (pred_ge (post_mem hμ0 hμ1 hr t).2 (hr t).1)
  nlinarith

open Classical in
/-- DEFINITION. The number of periods before `T` in which the predicted probability of `a*` is at
most `1 − ε`. -/
def badCount (μ₀ : ℝ) (r : ℕ → ℝ) (ε : ℝ) (T : ℕ) : ℕ :=
  ((range T).filter fun t => pred (post μ₀ r t) (r t) ≤ 1 - ε).card

/-- BRIDGE (Fudenberg–Levine counting lemma). For every horizon, the number of periods in which
the opponents' prediction of `a*` errs by at least `ε` is at most `log μ₀ / log (1 − ε)`. -/
theorem count_bound (hμ0 : 0 < μ₀) (hμ1 : μ₀ ≤ 1) (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (T : ℕ) :
    (badCount μ₀ r ε T : ℝ) ≤ Real.log μ₀ / Real.log (1 - ε) := by
  classical
  set q : ℕ → ℝ := fun t => pred (post μ₀ r t) (r t)
  set B := (range T).filter fun t => q t ≤ 1 - ε
  have hq0 : ∀ t, 0 ≤ q t := fun t =>
    le_trans (post_mem hμ0 hμ1 hr t).1.le (pred_ge (post_mem hμ0 hμ1 hr t).2 (hr t).1)
  have hq1 : ∀ t, q t ≤ 1 := fun t => pred_le_one (post_mem hμ0 hμ1 hr t).2 (hr t).2
  have hsplit := (prod_filter_mul_prod_filter_not (range T) (fun t => q t ≤ 1 - ε) q).symm
  have hB : ∏ t ∈ B, q t ≤ (1 - ε) ^ B.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun t _ => hq0 t) (fun t ht => (mem_filter.mp ht).2)
  have hnotB : ∏ t ∈ (range T).filter (fun t => ¬ q t ≤ 1 - ε), q t ≤ 1 :=
    prod_le_one₀ (fun t _ => hq0 t) (fun t _ => hq1 t)
  have hprod : μ₀ ≤ (1 - ε) ^ B.card := by
    calc μ₀ ≤ ∏ t ∈ range T, q t := prior_le_prod hμ0 hμ1 hr T
      _ = (∏ t ∈ B, q t) * ∏ t ∈ (range T).filter (fun t => ¬ q t ≤ 1 - ε), q t := hsplit
      _ ≤ (1 - ε) ^ B.card * 1 :=
          mul_le_mul hB hnotB (prod_nonneg fun t _ => hq0 t) (by positivity)
      _ = (1 - ε) ^ B.card := mul_one _
  have hlog : Real.log μ₀ ≤ B.card * Real.log (1 - ε) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hμ0 hprod
  have hneg : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [le_div_iff_of_neg hneg]
  exact hlog

/-- NAMED PREMISE. In every period before `T` in which the prediction of `a*` exceeds `1 − ε`,
the opponent's reply gives the long-run player at least `v`. -/
def StackelbergPremise (μ₀ : ℝ) (r : ℕ → ℝ) (ε v : ℝ) (x : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ t < T, 1 - ε < pred (post μ₀ r t) (r t) → v ≤ x t

/-- BRIDGE (Fudenberg–Levine payoff bound, finite horizon). Under the premise, with every
period worth at least `m ≤ v`, playing `a*` for `T` periods is worth, normalised and discounted
by `δ ∈ (0, 1)`, at least `(1 − δ^T) v − (1 − δ) L (v − m)` with `L = log μ₀ / log (1 − ε)`. -/
theorem payoff_bound (hμ0 : 0 < μ₀) (hμ1 : μ₀ ≤ 1) (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {v m δ : ℝ} {x : ℕ → ℝ} {T : ℕ} (hmv : m ≤ v)
    (hm : ∀ t, m ≤ x t) (hprem : StackelbergPremise μ₀ r ε v x T) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ ^ T) * v - (1 - δ) * (Real.log μ₀ / Real.log (1 - ε)) * (v - m) ≤
      (1 - δ) * ∑ t ∈ range T, δ ^ t * x t := by
  classical
  set q : ℕ → ℝ := fun t => pred (post μ₀ r t) (r t)
  set B := (range T).filter fun t => q t ≤ 1 - ε
  have hx : ∀ t ∈ range T, v - (v - m) * (if q t ≤ 1 - ε then 1 else 0) ≤ x t := by
    intro t ht
    split_ifs with h
    · linarith [hm t]
    · have := hprem t (mem_range.mp ht) (not_le.mp h); linarith
  have hsum : ∑ t ∈ range T, δ ^ t * (v - (v - m) * (if q t ≤ 1 - ε then 1 else 0)) ≤
      ∑ t ∈ range T, δ ^ t * x t :=
    sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hx t ht) (by positivity)
  have hexp : ∑ t ∈ range T, δ ^ t * (v - (v - m) * (if q t ≤ 1 - ε then 1 else 0)) =
      v * ∑ t ∈ range T, δ ^ t - (v - m) * ∑ t ∈ B, δ ^ t := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hBsum : ∑ t ∈ B, δ ^ t ≤ B.card := by
    calc ∑ t ∈ B, δ ^ t ≤ ∑ _t ∈ B, (1 : ℝ) :=
          sum_le_sum fun t _ => pow_le_one₀ hδ.le hδ1.le
      _ = B.card := by simp
  have hcount : (B.card : ℝ) ≤ Real.log μ₀ / Real.log (1 - ε) := count_bound hμ0 hμ1 hr hε hε1 T
  have hgeom : (1 - δ) * ∑ t ∈ range T, δ ^ t = 1 - δ ^ T := by
    have := geom_sum_mul δ T
    linarith [this]
  have h1d : 0 ≤ 1 - δ := by linarith
  have hvm : 0 ≤ v - m := by linarith
  calc (1 - δ ^ T) * v - (1 - δ) * (Real.log μ₀ / Real.log (1 - ε)) * (v - m)
      ≤ (1 - δ ^ T) * v - (1 - δ) * (B.card : ℝ) * (v - m) := by
        have := mul_le_mul_of_nonneg_left hcount h1d
        nlinarith
    _ ≤ (1 - δ ^ T) * v - (1 - δ) * (∑ t ∈ B, δ ^ t) * (v - m) := by
        have := mul_le_mul_of_nonneg_left hBsum h1d
        nlinarith
    _ = (1 - δ) * (v * ∑ t ∈ range T, δ ^ t - (v - m) * ∑ t ∈ B, δ ^ t) := by
        rw [← hgeom]; ring
    _ ≤ (1 - δ) * ∑ t ∈ range T, δ ^ t * x t := by
        rw [← hexp]; exact mul_le_mul_of_nonneg_left hsum h1d

/-- PROVED. As the horizon grows, the bound tends to `v − (1 − δ) L (v − m)`. -/
theorem bound_tendsto_T {v m δ L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun T : ℕ => (1 - δ ^ T) * v - (1 - δ) * L * (v - m)) atTop
      (𝓝 (v - (1 - δ) * L * (v - m))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hδ1
  have : Tendsto (fun T : ℕ => (1 - δ ^ T) * v - (1 - δ) * L * (v - m)) atTop
      (𝓝 ((1 - 0) * v - (1 - δ) * L * (v - m))) :=
    ((tendsto_const_nhds.sub h).mul tendsto_const_nhds).sub tendsto_const_nhds
  simpa using this

/-- PROVED. And that tends to `v` as `δ → 1`. -/
theorem bound_tendsto_delta (v m L : ℝ) :
    Tendsto (fun δ : ℝ => v - (1 - δ) * L * (v - m)) (𝓝 1) (𝓝 v) := by
  have : Tendsto (fun δ : ℝ => v - (1 - δ) * L * (v - m)) (𝓝 1)
      (𝓝 (v - (1 - 1) * L * (v - m))) :=
    tendsto_const_nhds.sub (((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds).mul
      tendsto_const_nhds)
  simpa using this

end

end Unification.Signalling.GameTheory.FudenbergLevine

#print axioms Unification.Signalling.GameTheory.FudenbergLevine.count_bound
#print axioms Unification.Signalling.GameTheory.FudenbergLevine.payoff_bound
#print axioms Unification.Signalling.GameTheory.FudenbergLevine.bound_tendsto_delta
