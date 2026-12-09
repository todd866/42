/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Samuelson's condition for a public good (quasi-linear utilities)

Finitely many individuals share a level `G ≥ 0` of a public good, made at constant marginal cost
`c` from a private good of which there are `ω` units in all. Individual `i` consumes `x i` of
the private good and has quasi-linear utility `x i + v i G`. Private consumption may be any real
number (transfers are unrestricted), which is what makes the quasi-linear case clean.

## Main results

* `pareto_maximises_surplus`: a Pareto-efficient allocation chooses a level of the public good
  that maximises total surplus `∑ i, v i G - c G` over all `G ≥ 0`.
* `samuelson_condition`: if moreover that level is positive and each `v i` is differentiable
  there, the sum of the individuals' marginal valuations (marginal rates of substitution of the
  public for the private good) equals the marginal cost: `∑ i, v' i = c`.

## Scope

Samuelson (1954) states the condition for general (not quasi-linear) utilities, with marginal
rates of substitution evaluated at the efficient allocation. With general utilities the
efficient level depends on the distribution of private consumption; that version is not proved
here.

## References

* P. A. Samuelson (1954), "The pure theory of public expenditure", *Review of Economics and
  Statistics* 36(4), 387–389.
-/

namespace FortyTwo.Economics.PublicGood

open Finset

variable {ι : Type*} [Fintype ι]

/-- DEFINITION. An allocation `(x, G)` is feasible: `G ≥ 0` and private consumption plus the
cost of the public good uses exactly the endowment `ω`. -/
def Feasible (c ω : ℝ) (x : ι → ℝ) (G : ℝ) : Prop := 0 ≤ G ∧ ∑ i, x i + c * G = ω

/-- DEFINITION. Pareto efficiency for quasi-linear utilities `x i + v i G`. -/
def ParetoEfficient (v : ι → ℝ → ℝ) (c ω : ℝ) (x : ι → ℝ) (G : ℝ) : Prop :=
  Feasible c ω x G ∧ ¬ ∃ x' G', Feasible c ω x' G' ∧
    (∀ i, x i + v i G ≤ x' i + v i G') ∧ ∃ i, x i + v i G < x' i + v i G'

/-- DEFINITION. Total surplus at public-good level `G`. -/
def surplus (v : ι → ℝ → ℝ) (c G : ℝ) : ℝ := ∑ i, v i G - c * G

/-- PROVED (helper). With quasi-linear utilities and unrestricted transfers, a Pareto-efficient
allocation chooses a level of the public good that maximises total surplus over all `G' ≥ 0`. -/
theorem pareto_maximises_surplus [Nonempty ι] {v : ι → ℝ → ℝ} {c ω : ℝ} {x : ι → ℝ} {G : ℝ}
    (h : ParetoEfficient v c ω x G) : ∀ G', 0 ≤ G' → surplus v c G' ≤ surplus v c G := by
  obtain ⟨⟨_, hx⟩, hno⟩ := h
  intro G' hG'
  by_contra hlt
  push Not at hlt
  set δ := surplus v c G' - surplus v c G with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  apply hno
  refine ⟨fun i => x i + v i G - v i G' + δ / n, G', ⟨hG', ?_⟩, fun i => ?_, ?_⟩
  · simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← hn, mul_div_cancel₀ _ n0.ne']
    simp only [hδ, surplus]
    linarith
  · have : 0 < δ / n := div_pos δ0 n0
    linarith
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, ?_⟩
    have : 0 < δ / n := div_pos δ0 n0
    linarith

/-- PROVED-WEAKER (Samuelson 1954, quasi-linear case only). At a Pareto-efficient allocation
with a positive level `G` of the public good, if each `v i` has derivative `v' i` at `G`, then
the marginal valuations sum to marginal cost: `∑ i, v' i = c`. -/
theorem samuelson_condition [Nonempty ι] {v : ι → ℝ → ℝ} {v' : ι → ℝ} {c ω : ℝ}
    {x : ι → ℝ} {G : ℝ} (h : ParetoEfficient v c ω x G) (hG : 0 < G)
    (hv : ∀ i, HasDerivAt (v i) (v' i) G) : ∑ i, v' i = c := by
  have hmax : IsLocalMax (surplus v c) G := by
    filter_upwards [Ioi_mem_nhds hG] with G' hG'
    exact pareto_maximises_surplus h G' (le_of_lt hG')
  have hd : HasDerivAt (surplus v c) (∑ i, v' i - c * 1) G := by
    have hs : HasDerivAt (fun y => ∑ i, v i y) (∑ i, v' i) G :=
      HasDerivAt.fun_sum (fun i _ => hv i)
    exact hs.sub ((hasDerivAt_id G).const_mul c)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

end FortyTwo.Economics.PublicGood
