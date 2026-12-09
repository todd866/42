/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Unification.Anthro.Price
import Anthro.LifeHistory.Hamilton
import Signalling.Games.CooperationRules

/-!
# Throughline: one Hamilton's rule, three places

Hamilton's rule `r · b > c` is proved separately in three places:

* `Anthro.LifeHistory.Hamilton.hamilton_genotypic` (regression form: `r` is the
  regression relatedness `Cov(y, g) / Var(g)`, `b` and `-c` are partial regression
  coefficients of a least-squares fit);
* `Unification.Anthro.Price.hamilton_rule_from_price` (upstream, group form: fitness
  `w = w₀ - c·z + b·Z_group` and `r = Var_G(Z) / Var(z)`);
* `Unification.Signalling.GameTheory.CooperationRules.kin_favoured_iff` (assortment form:
  a partner shares the actor's type with probability `r + (1 - r)·x`).

All three have the same shape: a selection response equals a positive scale factor times
`r · b - c`. That fact is proved once (`hamilton_sign`) and each form is derived from it
through the identity its own module proves.

The second result is a genuine link between two of the forms, not a shared shape:
in the linear group-benefit model the regression relatedness of `Hamilton.lean`
*equals* the between-group variance share `Var_G(Z) / Var(z)` of the upstream rule
(`regression_relatedness_eq_between_share`). It is derived by setting the 42 identity
`hamilton_genotypic_identity` against the upstream identity `linear_public_goods_price`.
As a consequence the upstream group rule is recovered from the 42 regression rule
(`group_rule_of_regression_rule`).

Labels: every theorem here is PROVED (a bridge between modules of this repository and
the upstream library; no published result is restated).
-/

namespace Unification.Throughline.Hamilton

open Finset Unification.Anthro.Price

/-! ## The one lemma -/

/-- PROVED. **The shape every Hamilton's rule shares.** If a positive quantity `W` times a
selection response `Δ` equals a positive scale `V` times `r · b - c`, then the response is
positive exactly when `c < r · b`. -/
theorem hamilton_sign {W V Δ r b c : ℝ} (hW : 0 < W) (hV : 0 < V)
    (h : W * Δ = V * (r * b - c)) : 0 < Δ ↔ c < r * b := by
  constructor
  · intro hΔ
    have : 0 < V * (r * b - c) := h ▸ mul_pos hW hΔ
    have := (pos_iff_pos_of_mul_pos this).mp hV
    linarith
  · intro hc
    have : 0 < W * Δ := h ▸ mul_pos hV (by linarith)
    exact (pos_iff_pos_of_mul_pos this).mp hW

/-! ## Three instances -/

section Instances

variable {ι : Type*}

/-- PROVED. **Regression form as an instance.** The genotypic Hamilton–Price identity of
`Anthro.LifeHistory.Hamilton` (with faithful transmission) fits `hamilton_sign` with
`W = w̄`, `V = Var(g)`, `r = relatedness`, `b = β₂`, `c = -β₁`. -/
theorem regression_form_instance {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y : ι → ℝ} {a β₁ β₂ : ℝ}
    (hLS : Anthro.LifeHistory.Hamilton.IsLeastSquares s q w g y a β₁ β₂)
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q g) :
    0 < traitChange s q w g g ↔
      -β₁ < Anthro.LifeHistory.Hamilton.relatedness s q g y * β₂ := by
  have h := Anthro.LifeHistory.Hamilton.hamilton_genotypic_identity (g' := g) hq hq0 hLS
    hw.ne' hvar.ne'
  rw [transmissionTerm_faithful, add_zero] at h
  exact hamilton_sign hw hvar h

/-- PROVED. **Assortment form as an instance.** In the assortment model of
`CooperationRules`, the payoff gap between a cooperator and a defector is `r · b - c` at
every population frequency `x`; it fits `hamilton_sign` with `W = V = 1`. -/
theorem assortment_gap (b c r x : ℝ) :
    Unification.Signalling.GameTheory.CooperationRules.kinC b c r x -
        Unification.Signalling.GameTheory.CooperationRules.kinD b r x = r * b - c := by
  unfold Unification.Signalling.GameTheory.CooperationRules.kinC
    Unification.Signalling.GameTheory.CooperationRules.kinD
  ring

/-- PROVED. The assortment-form rule `kin_favoured_iff` read through `hamilton_sign`:
at any one frequency `x`, cooperators earn strictly more iff `c < r · b`; with `b > 0`
this is the condition `c / b < r` of `kin_favoured_iff`. -/
theorem assortment_form_instance {b c r : ℝ} (hb : 0 < b) (x : ℝ) :
    (Unification.Signalling.GameTheory.CooperationRules.kinD b r x <
        Unification.Signalling.GameTheory.CooperationRules.kinC b c r x) ↔
      c / b < r := by
  have h := hamilton_sign (W := 1) (V := 1)
    (Δ := Unification.Signalling.GameTheory.CooperationRules.kinC b c r x -
      Unification.Signalling.GameTheory.CooperationRules.kinD b r x)
    (r := r) (b := b) (c := c) one_pos one_pos (by simp [assortment_gap])
  rw [div_lt_iff₀ hb, sub_pos] at *
  exact h

/-- PROVED. Pointwise and uniform forms agree: the assortment rule at one frequency is the
same condition as `kin_favoured_iff` over all frequencies, because the gap does not depend
on `x`. -/
theorem assortment_pointwise_iff_uniform {b c r : ℝ} (hb : 0 < b) (x : ℝ) :
    (Unification.Signalling.GameTheory.CooperationRules.kinD b r x <
        Unification.Signalling.GameTheory.CooperationRules.kinC b c r x) ↔
      ∀ x' : ℝ, 0 ≤ x' → x' ≤ 1 →
        Unification.Signalling.GameTheory.CooperationRules.kinD b r x' <
          Unification.Signalling.GameTheory.CooperationRules.kinC b c r x' := by
  rw [assortment_form_instance hb x,
    Unification.Signalling.GameTheory.CooperationRules.kin_favoured_iff hb]

end Instances

/-! ## Group form: the two relatednesses coincide -/

section Group

variable {ι γ : Type*} [DecidableEq γ]

/-- PROVED. In the linear group-benefit model `w = w₀ - c·z + b·Z_group` (exactly, on the
population), the coefficients `(w₀, -c, b)` are a least-squares fit of `w` on own trait
`z` and group mean trait `Z_group`: the residual is zero. -/
theorem linear_group_model_isLeastSquares {s : Finset ι} {grp : ι → γ}
    {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z w : ι → ℝ)
    (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i)) :
    Anthro.LifeHistory.Hamilton.IsLeastSquares s q w z
      (fun i => groupMean s q grp z (grp i)) w0 (-c) b := by
  intro a' β₁' β₂'
  have h0 : Anthro.LifeHistory.Hamilton.sse s q w z
      (fun i => groupMean s q grp z (grp i)) w0 (-c) b = 0 := by
    unfold Anthro.LifeHistory.Hamilton.sse Anthro.LifeHistory.Hamilton.residual wMean
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only
    rw [hw_def i hi]
    ring
  rw [h0]
  unfold Anthro.LifeHistory.Hamilton.sse wMean
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hq0 i hi) (sq_nonneg _)

/-- PROVED. **The regression relatedness is the between-group variance share.** In the
linear group-benefit model with `b ≠ 0`, `w̄ ≠ 0` and `Var(z) ≠ 0`, the regression
relatedness `Cov(Z_group, z) / Var(z)` of `Anthro.LifeHistory.Hamilton` equals the
upstream coefficient `Var_G(Z) / Var(z)`. Derived by equating
`hamilton_genotypic_identity` (42) with `linear_public_goods_price` (upstream). -/
theorem regression_relatedness_eq_between_share {s : Finset ι} {G : Finset γ}
    {grp : ι → γ} (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z w : ι → ℝ)
    (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i))
    (hw : wMean s q w ≠ 0) (hvar : wVar s q z ≠ 0) (hb : b ≠ 0) :
    Anthro.LifeHistory.Hamilton.relatedness s q z (fun i => groupMean s q grp z (grp i)) =
      wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z := by
  have h42 := Anthro.LifeHistory.Hamilton.hamilton_genotypic_identity (g' := z) hq hq0
    (linear_group_model_isLeastSquares hq0 w0 b c z w hw_def) hw hvar
  have hup := linear_public_goods_price hgrp hq hq0 w0 b c z w hw_def hw
  rw [transmissionTerm_faithful, add_zero] at h42
  rw [h42] at hup
  rw [eq_div_iff hvar]
  have : wVar s q z * (Anthro.LifeHistory.Hamilton.relatedness s q z
      (fun i => groupMean s q grp z (grp i)) * b) =
      b * wVar G (groupWeight s q grp) (groupMean s q grp z) := by linarith
  have h2 : b * (Anthro.LifeHistory.Hamilton.relatedness s q z
      (fun i => groupMean s q grp z (grp i)) * wVar s q z) =
      b * wVar G (groupWeight s q grp) (groupMean s q grp z) := by linarith
  exact mul_left_cancel₀ hb h2

/-- PROVED. **The upstream group rule follows from the 42 regression rule.** Under the
hypotheses of `Unification.Anthro.Price.hamilton_rule_from_price` plus `b ≠ 0`, its
conclusion is obtained from `Anthro.LifeHistory.Hamilton.hamilton_genotypic` and
`regression_relatedness_eq_between_share`, without the multilevel Price expansion. -/
theorem group_rule_of_regression_rule {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z w : ι → ℝ)
    (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i))
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q z) (hb : b ≠ 0) :
    0 < traitChange s q w z z ↔
      c < b * (wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z) := by
  have h := Anthro.LifeHistory.Hamilton.hamilton_genotypic (g' := z) hq hq0
    (linear_group_model_isLeastSquares hq0 w0 b c z w hw_def) hw hvar
    (transmissionTerm_faithful s q w z)
  rw [h, regression_relatedness_eq_between_share hgrp hq hq0 w0 b c z w hw_def hw.ne'
    hvar.ne' hb, neg_neg, mul_comm]

/-- PROVED. The two group-form statements agree: the rule recovered from the 42
regression form and the upstream `hamilton_rule_from_price` state the same condition. -/
theorem group_rule_agrees_with_upstream {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (w0 b c : ℝ) (z w : ι → ℝ)
    (hw_def : ∀ i ∈ s, w i = w0 - c * z i + b * groupMean s q grp z (grp i))
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q z) (hb : b ≠ 0) :
    (0 < traitChange s q w z z ↔
      c < b * (wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z)) ∧
    (0 < traitChange s q w z z ↔
      c < b * (wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z)) :=
  ⟨group_rule_of_regression_rule hgrp hq hq0 w0 b c z w hw_def hw hvar hb,
    hamilton_rule_from_price hgrp hq hq0 w0 b c z w hw_def hw hvar⟩

end Group

end Unification.Throughline.Hamilton
