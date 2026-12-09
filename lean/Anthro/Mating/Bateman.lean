/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bateman gradients

Classical sources: Bateman (1948, *Intra-sexual selection in …* [title abridged], Heredity 2,
349–368 [verify]); Arnold (1994, *Bateman's principles and the measurement of sexual selection
in …* [title abridged], American Naturalist 144, S126–S149). Applied to human societies only.

## Model

A finite set `s` of people of one sex. Person `i` has mating success `x i` (number of mates)
and reproductive success `y i` (offspring, summed over mates). With deviations from the mean
`dx`, `dy`, sums of squares and products `Sxx = ∑ dx²`, `Sxy = ∑ dx·dy`, the Bateman gradient is
the least-squares slope `β = Sxy / Sxx` and the residual is `e = dy - β·dx`.

## Main results

* `var_decomp` (BRIDGE, the standard least-squares decomposition): `Syy = β²·Sxx + ∑ e²` and `∑ dx·e = 0`: the variance in reproductive
  success is the mating-success variance times the squared gradient, plus an uncorrelated
  residual. Exact in any finite population.
* `var_decomp_mean` (PROVED): the same identity divided by the population size.
* `constant_fecundity` (PROVED): if every mating yields `c` offspring, `β = c` and `e = 0`.
* `selGrad_eq` (PROVED): the selection gradient on mating success, computed on relative
  fitness `y / ȳ`, equals `β / ȳ`.
* `steeper_stronger` (BRIDGE, Arnold 1994): if each child has one mother and one father
  (equal total offspring) and the sexes are equally numerous, the sex with the steeper Bateman
  gradient has the larger selection gradient on mating success. The gradients are slopes only
  where mating success varies (`Sxx ≠ 0`); otherwise `grad` is `0` by Lean's convention.
-/

namespace Anthro.Mating.Bateman

open Finset

variable {ι : Type*}

/-- DEFINITION. Mean of `x` over `s`. -/
noncomputable def mean (s : Finset ι) (x : ι → ℝ) : ℝ := (∑ i ∈ s, x i) / s.card

/-- DEFINITION. Deviation from the mean. -/
noncomputable def dev (s : Finset ι) (x : ι → ℝ) (i : ι) : ℝ := x i - mean s x

/-- DEFINITION. Sum of products of deviations. -/
noncomputable def S (s : Finset ι) (x y : ι → ℝ) : ℝ := ∑ i ∈ s, dev s x i * dev s y i

/-- DEFINITION. Bateman gradient: least-squares slope of reproductive on mating success. -/
noncomputable def grad (s : Finset ι) (x y : ι → ℝ) : ℝ := S s x y / S s x x

/-- DEFINITION. Residual reproductive success not explained by mating success. -/
noncomputable def resid (s : Finset ι) (x y : ι → ℝ) (i : ι) : ℝ :=
  dev s y i - grad s x y * dev s x i

/-- DEFINITION. Reproductive success: offspring `o i j` summed over the mates `j` of `i`. -/
def RS {κ : Type*} (mates : ι → Finset κ) (o : ι → κ → ℝ) (i : ι) : ℝ := ∑ j ∈ mates i, o i j

/-- DEFINITION. Mating success: number of mates. -/
def MS {κ : Type*} (mates : ι → Finset κ) (i : ι) : ℝ := ((mates i).card : ℝ)

/-- BRIDGE. Exact regression decomposition: `Syy = β²·Sxx + ∑ e²`, and the residual is
uncorrelated with mating success, whenever mating success varies (`Sxx ≠ 0`). -/
theorem var_decomp (s : Finset ι) (x y : ι → ℝ) (h : S s x x ≠ 0) :
    S s y y = grad s x y ^ 2 * S s x x + ∑ i ∈ s, resid s x y i ^ 2 ∧
    ∑ i ∈ s, dev s x i * resid s x y i = 0 := by
  set β := grad s x y with hβ
  have hb : β * S s x x = S s x y := by rw [hβ, grad]; field_simp
  have e1 : ∑ i ∈ s, resid s x y i ^ 2 =
      S s y y - 2 * β * S s x y + β ^ 2 * S s x x := by
    unfold resid S
    rw [← hβ]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, dev s x i * resid s x y i = S s x y - β * S s x x := by
    unfold resid S
    rw [← hβ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  constructor
  · rw [e1]; linear_combination (-2 * β) * hb
  · rw [e2, hb]; ring

/-- PROVED. The decomposition in variance form (divide by the population size). -/
theorem var_decomp_mean (s : Finset ι) (x y : ι → ℝ) (h : S s x x ≠ 0) :
    S s y y / s.card = grad s x y ^ 2 * (S s x x / s.card) +
      (∑ i ∈ s, resid s x y i ^ 2) / s.card := by
  rw [(var_decomp s x y h).1]; ring

/-- PROVED (helper). Scaling a variable scales its deviations. -/
lemma dev_mul (s : Finset ι) (c : ℝ) (x : ι → ℝ) (i : ι) :
    dev s (fun j => c * x j) i = c * dev s x i := by
  unfold dev mean; rw [← mul_sum]; ring

/-- PROVED. If every mating yields `c` offspring (`RS = c · MS`), the Bateman gradient is `c`
and the residual vanishes. -/
theorem constant_fecundity {κ : Type*} (s : Finset ι) (mates : ι → Finset κ) (c : ℝ)
    (h : S s (MS mates) (MS mates) ≠ 0) :
    grad s (MS mates) (RS mates fun _ _ => c) = c ∧
    ∀ i, resid s (MS mates) (RS mates fun _ _ => c) i = 0 := by
  have hy : RS mates (fun _ _ => c) = fun i => c * MS mates i := by
    funext i; simp [RS, MS, mul_comm]
  have hg : grad s (MS mates) (RS mates fun _ _ => c) = c := by
    rw [hy, grad, S]
    simp only [dev_mul]
    rw [show (∑ i ∈ s, dev s (MS mates) i * (c * dev s (MS mates) i)) =
      c * S s (MS mates) (MS mates) by rw [S, mul_sum]; exact sum_congr rfl fun i _ => by ring]
    field_simp
  refine ⟨hg, fun i => ?_⟩
  unfold resid; rw [hg, hy, dev_mul]; ring

/-- DEFINITION. Selection gradient on mating success: regression of relative fitness `y / ȳ`
on `x`. -/
noncomputable def selGrad (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  grad s x (fun i => y i / mean s y)

/-- PROVED. The selection gradient on mating success is the Bateman gradient divided by mean
reproductive success. -/
theorem selGrad_eq (s : Finset ι) (x y : ι → ℝ) :
    selGrad s x y = grad s x y / mean s y := by
  have : (fun i => y i / mean s y) = fun i => (mean s y)⁻¹ * y i := by
    funext i; ring
  unfold selGrad grad; rw [this]
  have hS : S s x (fun i => (mean s y)⁻¹ * y i) = (mean s y)⁻¹ * S s x y := by
    unfold S; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [dev_mul]; ring
  rw [hS]; ring

/-- BRIDGE (Arnold 1994). Two sexes, `s` (one sex) and `t` (the other).
Each child has one parent in each, so total reproductive success is equal (`htot`); the sexes
are equally numerous (`hcard`).
Then the sex with the steeper Bateman gradient has the larger selection gradient on mating
success. The gradients are slopes only where `Sxx ≠ 0`; otherwise `grad` is `0` by Lean's
division convention and the comparison carries no biological content. -/
theorem steeper_stronger {κ : Type*} (s : Finset ι) (t : Finset κ)
    (x y : ι → ℝ) (x' y' : κ → ℝ)
    (htot : ∑ i ∈ s, y i = ∑ j ∈ t, y' j) (hcard : s.card = t.card)
    (hpos : 0 < ∑ i ∈ s, y i) :
    selGrad t x' y' < selGrad s x y ↔ grad t x' y' < grad s x y := by
  have hm : mean s y = mean t y' := by unfold mean; rw [htot, hcard]
  have hc : (0 : ℝ) < s.card := by
    have : s.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, sum_empty] at hpos; exact lt_irrefl 0 hpos
    exact_mod_cast this.card_pos
  have hmp : 0 < mean s y := div_pos hpos hc
  rw [selGrad_eq, selGrad_eq, ← hm]
  exact div_lt_div_iff_of_pos_right hmp

end Anthro.Mating.Bateman
