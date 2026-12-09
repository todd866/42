/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Group selection in the donation game: the exact two-level (Price) condition

Nowak's group-selection rule `b/c > 1 + n/m` (Traulsen & Nowak 2006) is derived under weak
selection and rare group splitting, from fixation probabilities at two levels; it is an
approximation and is not formalised here. This file proves the exact one-generation statement
that underlies every group-selection argument: the change in cooperator frequency splits into a
between-group term and a within-group term (Price 1972; Hamilton 1975), with closed forms for
the donation game.

Model. `m` groups of `n ≥ 2` individuals; group `g` has `j g` cooperators. A cooperator pays
`c` and its benefit `b` is shared equally among the other `n - 1` members of its group.
Fitness is a baseline `w₀` plus payoff:
`W_C(g) = w₀ + b (j g - 1)/(n - 1) - c`, `W_D(g) = w₀ + b (j g)/(n - 1)`.
Reproduction is proportional to fitness over the whole population.

* `within_group_defectors_win`: in every group, a defector's fitness exceeds a cooperator's by
  `c + b/(n - 1)`.
* `group_mean_fitness`: a group's mean fitness is `w₀ + (b - c) p_g`, where `p_g = j g / n`.
* `price_identity`: `Cov(W, z) = (b - c) Var_between(p) - (c + b/(n-1)) E[p (1 - p)]`.
* `cooperation_increases_iff`: if mean fitness is positive, `pbar < pNext` iff
  `(c + b/(n - 1)) · E_g[p_g (1 - p_g)] < (b - c) · Var_g(p_g)`.

Here `pNext` is total cooperator fitness over total fitness. The theorem does not assume
`j g ≤ n` or non-negative individual fitness; when those hold, `pNext` is the cooperator
frequency after one generation of fitness-proportional reproduction. Under them, cooperation
spreads exactly when between-group variance in cooperation, weighted by the
group-level gain `b - c`, outweighs within-group variance weighted by the individual-level loss.

## References
* M. A. Nowak, *Five rules for the evolution of cooperation*, Science 314 (2006), 1560–1563.
* A. Traulsen & M. A. Nowak, *Evolution of cooperation by multilevel selection*, Proc. Natl.
  Acad. Sci. USA 103 (2006), 10952–10955.
* G. R. Price, *Extension of covariance selection mathematics*, Ann. Hum. Genet. 35 (1972),
  485–490.
* W. D. Hamilton, *Innate social aptitudes of man: an approach from evolutionary genetics*, in
  R. Fox (ed.), *Biosocial Anthropology* (1975), 133–155.
-/

open Finset
open scoped BigOperators

namespace Unification.Signalling.GameTheory.GroupSelection

noncomputable section

variable {m : ℕ} (n : ℕ) (w₀ b c : ℝ) (j : Fin m → ℕ)

/-- DEFINITION. Fitness of a cooperator and of a defector in group `g`. -/
def WC (g : Fin m) : ℝ := w₀ + b * ((j g : ℝ) - 1) / ((n : ℝ) - 1) - c
def WD (g : Fin m) : ℝ := w₀ + b * (j g : ℝ) / ((n : ℝ) - 1)

/-- DEFINITION. Cooperator share of group `g`, mean share, between-group variance and mean
within-group variance. -/
def p (g : Fin m) : ℝ := (j g : ℝ) / n
def pbar : ℝ := (∑ g, p n j g) / m
def varB : ℝ := (∑ g, p n j g ^ 2) / m - pbar n j ^ 2
def varW : ℝ := (∑ g, p n j g * (1 - p n j g)) / m

/-- DEFINITION. Total fitness of cooperators, total fitness, mean fitness, and the cooperator
frequency after one generation of fitness-proportional reproduction. -/
def coopFit : ℝ := ∑ g, (j g : ℝ) * WC n w₀ b c j g
def totFit : ℝ := ∑ g, ((j g : ℝ) * WC n w₀ b c j g + ((n : ℝ) - j g) * WD n w₀ b j g)
def Wbar : ℝ := totFit n w₀ b c j / (n * m)
def pNext : ℝ := coopFit n w₀ b c j / totFit n w₀ b c j

/-- BRIDGE. Within every group a defector's fitness exceeds a cooperator's by
`c + b/(n - 1)`. -/
theorem within_group_defectors_win (hn : 2 ≤ n) (g : Fin m) :
    WD n w₀ b j g - WC n w₀ b c j g = c + b / ((n : ℝ) - 1) := by
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold WD WC
  field_simp
  ring

/-- BRIDGE. Mean fitness of group `g` is `w₀ + (b - c) p_g`. -/
theorem group_mean_fitness (hn : 2 ≤ n) (g : Fin m) :
    ((j g : ℝ) * WC n w₀ b c j g + ((n : ℝ) - j g) * WD n w₀ b j g) / n =
      w₀ + (b - c) * p n j g := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  unfold WC WD p
  field_simp
  ring

theorem coopFit_eq (hn : 2 ≤ n) :
    coopFit n w₀ b c j = (w₀ - c - b / ((n : ℝ) - 1)) * (∑ g, (j g : ℝ)) +
      b / ((n : ℝ) - 1) * ∑ g, (j g : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold coopFit
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold WC
  field_simp
  ring

theorem totFit_eq (hn : 2 ≤ n) :
    totFit n w₀ b c j = (n : ℝ) * (w₀ * m + (b - c) * ∑ g, p n j g) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  unfold totFit
  have : ∀ g, (j g : ℝ) * WC n w₀ b c j g + ((n : ℝ) - j g) * WD n w₀ b j g =
      (n : ℝ) * (w₀ + (b - c) * p n j g) := fun g => by
    rw [← group_mean_fitness n w₀ b c j hn g]; field_simp
  rw [Finset.sum_congr rfl fun g _ => this g, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- BRIDGE (Price equation, two levels). With `n ≥ 2` and `m ≥ 1`, the covariance between
fitness and cooperation is `(b - c) Var_between - (c + b/(n - 1)) E[p (1 - p)]`. -/
theorem price_identity (hn : 2 ≤ n) (hm : 0 < m) :
    coopFit n w₀ b c j / (n * m) - Wbar n w₀ b c j * pbar n j =
      (b - c) * varB n j - (c + b / ((n : ℝ) - 1)) * varW n j := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hS1 : ∑ g, p n j g = (∑ g, (j g : ℝ)) / n := by
    unfold p; rw [Finset.sum_div]
  have hS2 : ∑ g, p n j g ^ 2 = (∑ g, (j g : ℝ) ^ 2) / n ^ 2 := by
    unfold p; rw [Finset.sum_div]; simp [div_pow]
  have hS3 : ∑ g, p n j g * (1 - p n j g) = ∑ g, p n j g - ∑ g, p n j g ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ => ?_; ring
  unfold Wbar varB varW pbar
  rw [coopFit_eq n w₀ b c j hn, totFit_eq n w₀ b c j hn, hS3, hS1, hS2]
  field_simp
  ring

/-- BRIDGE. If mean fitness is positive, `pbar < pNext` (cooperator frequency rises over one
generation, when `j g ≤ n` and individual fitnesses are non-negative) iff
`(c + b/(n - 1)) · E[p(1 - p)] < (b - c) · Var_between(p)`. -/
theorem cooperation_increases_iff (hn : 2 ≤ n) (hm : 0 < m) (hW : 0 < Wbar n w₀ b c j) :
    pbar n j < pNext n w₀ b c j ↔
      (c + b / ((n : ℝ) - 1)) * varW n j < (b - c) * varB n j := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (0 : ℝ) < n * m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hT : 0 < totFit n w₀ b c j := by
    have := hW; unfold Wbar at this; exact (div_pos_iff_of_pos_right hnm).mp this
  have hid := price_identity n w₀ b c j hn hm
  have hnext : pNext n w₀ b c j - pbar n j =
      (coopFit n w₀ b c j / (n * m) - Wbar n w₀ b c j * pbar n j) / Wbar n w₀ b c j := by
    unfold pNext Wbar
    field_simp
  rw [← sub_pos, hnext, div_pos_iff_of_pos_right hW, hid, sub_pos]

/-- PROVED (non-vacuity). Two groups of two, one all-cooperator and one all-defector, with
`w₀ = 1`, `b = 2`, `c = 1`: mean fitness is positive and cooperator frequency rises. -/
theorem cooperation_increases_witness :
    0 < Wbar 2 1 2 1 ![2, 0] ∧ pbar 2 ![2, 0] < pNext 2 1 2 1 ![2, 0] := by
  have hW : 0 < Wbar 2 1 2 1 ![2, 0] := by
    simp [Wbar, totFit, WC, WD, Fin.sum_univ_two]; norm_num
  refine ⟨hW, (cooperation_increases_iff 2 1 2 1 ![2, 0] le_rfl two_pos hW).mpr ?_⟩
  simp [varW, varB, pbar, p, Fin.sum_univ_two]; norm_num

end

end Unification.Signalling.GameTheory.GroupSelection

#print axioms Unification.Signalling.GameTheory.GroupSelection.within_group_defectors_win
#print axioms Unification.Signalling.GameTheory.GroupSelection.group_mean_fitness
#print axioms Unification.Signalling.GameTheory.GroupSelection.price_identity
#print axioms Unification.Signalling.GameTheory.GroupSelection.cooperation_increases_iff
#print axioms Unification.Signalling.GameTheory.GroupSelection.cooperation_increases_witness
