/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Asymmetric defence of body stores: the ratchet, stylised

Speakman (2018, *The evolution of body fatness: trading off disease and predation risk*,
Journal of Experimental Biology 221, jeb167254 [verify]) for the dual-intervention-point
model; Speakman (2008, *Thrifty genes for obesity, an attractive but flawed idea, and an
alternative perspective: the 'drifty gene' hypothesis*, International Journal of Obesity 32,
1611–1617 [verify]). Related: `Anthro.Medicine.Mismatch`.

## Model (DEFINITION)

The body store `E` takes integer values. Each period the environment pushes it up or down
by one unit with probability `1/2` each. At the lower intervention point `L` a downward push
is resisted with probability `β_L`; at the upper point `U` (`L ≠ U`) an upward push is
resisted with probability `β_U`. A resisted push leaves the store where it is. Strong lower
and weak upper defence means `β_U < β_L`.

The law of the store is represented by expectations: from an initial finite distribution
(weights `w ≥ 0` on a finite set `S`), the expectation of `f` after `t` periods is
`law t f = ∑_{E ∈ S} w E · (Kᵗ f)(E)`, where `K` is the one-period transition operator on
functions. `mean t` is the expected store and `prob t x` the probability of being at `x`.

## Main results

* `K_id_sub` (PROVED): the one-period expected change from store `E` is
  `(β_L [E = L] − β_U [E = U]) / 2`.
* `drift_exact` (PROVED): `mean (t+1) − mean t = (β_L · prob t L − β_U · prob t U) / 2`.
* `ratchet` (PROVED): with no upper defence (`β_U = 0`) and `0 ≤ β_L ≤ 1`, the expected store
  never falls, and after `t` periods it has risen by exactly `(β_L / 2) ∑_{s < t} prob s L`.
-/

namespace Anthro.Appetite.Ratchet

open Finset

/-- DEFINITION. One-period transition operator on functions of the store. -/
noncomputable def K (βL βU : ℝ) (L U : ℤ) (f : ℤ → ℝ) (E : ℤ) : ℝ :=
  (1 / 2) * (if E = U then βU * f E + (1 - βU) * f (E + 1) else f (E + 1)) +
    (1 / 2) * (if E = L then βL * f E + (1 - βL) * f (E - 1) else f (E - 1))

/-- DEFINITION. Expectation of `f` after `t` periods from weights `w` on `S`. -/
noncomputable def law (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ)
    (f : ℤ → ℝ) : ℝ :=
  ∑ E ∈ S, w E * (K βL βU L U)^[t] f E

/-- DEFINITION. Expected store after `t` periods. -/
noncomputable def mean (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ) : ℝ :=
  law βL βU L U S w t (fun E => (E : ℝ))

/-- DEFINITION. Probability of being at store `x` after `t` periods. -/
noncomputable def prob (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ) (x : ℤ) :
    ℝ :=
  law βL βU L U S w t (fun E => if E = x then 1 else 0)

variable {βL βU : ℝ} {L U : ℤ} {S : Finset ℤ} {w : ℤ → ℝ}

/-- PROVED (helper). The expected one-period change from `E`. -/
theorem K_id_sub (hLU : L ≠ U) (E : ℤ) :
    K βL βU L U (fun E => (E : ℝ)) E - E =
      (βL * (if E = L then 1 else 0) - βU * (if E = U then 1 else 0)) / 2 := by
  unfold K
  by_cases hU : E = U
  · have hL : E ≠ L := fun h => hLU (h ▸ hU)
    simp only [if_pos hU, if_neg hL]; rw [hU]; push_cast; ring
  · by_cases hL : E = L
    · simp only [if_pos hL, if_neg hU]; rw [hL]; push_cast; ring
    · simp only [if_neg hL, if_neg hU]; push_cast; ring

/-- PROVED (helper). `K` commutes with linear combinations. -/
lemma K_lin (a b : ℝ) (f g : ℤ → ℝ) :
    K βL βU L U (fun E => a * f E + b * g E) =
      fun E => a * K βL βU L U f E + b * K βL βU L U g E := by
  funext E; unfold K; split_ifs <;> ring

/-- PROVED (helper). Iterates of `K` commute with linear combinations. -/
lemma iter_lin (t : ℕ) : ∀ (a b : ℝ) (f g : ℤ → ℝ),
    (K βL βU L U)^[t] (fun E => a * f E + b * g E) =
      fun E => a * (K βL βU L U)^[t] f E + b * (K βL βU L U)^[t] g E := by
  induction t with
  | zero => intro a b f g; rfl
  | succ t ih =>
    intro a b f g
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      K_lin, ih]

/-- PROVED (helper). One more period is one more application of `K` inside. -/
lemma law_succ (t : ℕ) (f : ℤ → ℝ) :
    law βL βU L U S w (t + 1) f = law βL βU L U S w t (K βL βU L U f) := by
  unfold law
  rw [Function.iterate_succ_apply]

/-- PROVED (helper). `law t` is linear. -/
lemma law_lin (t : ℕ) (a b : ℝ) (f g : ℤ → ℝ) :
    law βL βU L U S w t (fun E => a * f E + b * g E) =
      a * law βL βU L U S w t f + b * law βL βU L U S w t g := by
  unfold law
  rw [iter_lin, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun E _ => by ring

/-- PROVED. Exact drift: `mean (t+1) − mean t = (β_L prob t L − β_U prob t U)/2`. -/
theorem drift_exact (hLU : L ≠ U) (t : ℕ) :
    mean βL βU L U S w (t + 1) - mean βL βU L U S w t =
      (βL * prob βL βU L U S w t L - βU * prob βL βU L U S w t U) / 2 := by
  unfold mean prob
  rw [law_succ]
  have hK : K βL βU L U (fun E => (E : ℝ)) =
      fun E : ℤ => 1 * (E : ℝ) + 1 * ((βL / 2) * (if E = L then 1 else 0) +
        (-(βU / 2)) * (if E = U then 1 else 0)) := by
    funext E
    have := K_id_sub (βL := βL) (βU := βU) hLU E
    linarith
  have hlin2 : ∀ f g : ℤ → ℝ, ∀ a b : ℝ,
      law βL βU L U S w t (fun E => a * f E + b * g E) =
        a * law βL βU L U S w t f + b * law βL βU L U S w t g :=
    fun f g a b => law_lin t a b f g
  rw [hK, hlin2, hlin2]
  ring

/-- PROVED (helper). With `β`s in `[0, 1]`, `K` preserves non-negativity. -/
lemma K_nonneg (hL0 : 0 ≤ βL) (hL1 : βL ≤ 1) (hU0 : 0 ≤ βU) (hU1 : βU ≤ 1) {f : ℤ → ℝ}
    (hf : ∀ E, 0 ≤ f E) (E : ℤ) : 0 ≤ K βL βU L U f E := by
  unfold K
  have a := hf E; have b := hf (E + 1); have c := hf (E - 1)
  have h1 : 0 ≤ (if E = U then βU * f E + (1 - βU) * f (E + 1) else f (E + 1)) := by
    split_ifs
    · exact add_nonneg (mul_nonneg hU0 a) (mul_nonneg (by linarith) b)
    · exact b
  have h2 : 0 ≤ (if E = L then βL * f E + (1 - βL) * f (E - 1) else f (E - 1)) := by
    split_ifs
    · exact add_nonneg (mul_nonneg hL0 a) (mul_nonneg (by linarith) c)
    · exact c
  positivity

/-- PROVED (helper). Probabilities are non-negative. -/
lemma prob_nonneg (hw : ∀ E ∈ S, 0 ≤ w E) (hL0 : 0 ≤ βL) (hL1 : βL ≤ 1) (hU0 : 0 ≤ βU)
    (hU1 : βU ≤ 1) (t : ℕ) (x : ℤ) : 0 ≤ prob βL βU L U S w t x := by
  unfold prob law
  have hit : ∀ (t : ℕ) (f : ℤ → ℝ), (∀ E, 0 ≤ f E) → ∀ E, 0 ≤ (K βL βU L U)^[t] f E := by
    intro t
    induction t with
    | zero => intro f hf E; exact hf E
    | succ t ih =>
      intro f hf E
      rw [Function.iterate_succ_apply]
      exact ih _ (K_nonneg hL0 hL1 hU0 hU1 hf) E
  exact sum_nonneg fun E hE => mul_nonneg (hw E hE)
    (hit t _ (fun E => by split_ifs <;> norm_num) E)

/-- PROVED. The ratchet: with no upper defence (`β_U = 0`) and `0 ≤ β_L ≤ 1`, the expected
store never falls, and `mean t − mean 0 = (β_L / 2) ∑_{s < t} prob s L`. -/
theorem ratchet (hLU : L ≠ U) (hw : ∀ E ∈ S, 0 ≤ w E) (hL0 : 0 ≤ βL) (hL1 : βL ≤ 1) :
    Monotone (mean βL 0 L U S w) ∧
      ∀ t, mean βL 0 L U S w t - mean βL 0 L U S w 0 =
        βL / 2 * ∑ s ∈ range t, prob βL 0 L U S w s L := by
  have hstep : ∀ t, mean βL 0 L U S w (t + 1) - mean βL 0 L U S w t =
      βL / 2 * prob βL 0 L U S w t L := by
    intro t; rw [drift_exact hLU]; ring
  refine ⟨monotone_nat_of_le_succ fun t => ?_, fun t => ?_⟩
  · have := hstep t
    have := mul_nonneg (div_nonneg hL0 zero_le_two)
      (prob_nonneg (L := L) (U := U) hw hL0 hL1 le_rfl zero_le_one t L)
    linarith
  · induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, mul_add, ← ih, ← hstep t]; ring

end Anthro.Appetite.Ratchet
