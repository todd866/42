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

Speakman (2007, *A nonadaptive scenario explaining the genetic predisposition to obesity: the
"…" hypothesis* [title abridged], Cell Metabolism 6, 5–12 [verify]) for the dual
intervention point model; Speakman (2008, *Thrifty genes for obesity, an attractive but
flawed idea, and an alternative perspective: the 'drifty gene' hypothesis*, International
Journal of Obesity 32, 1611–1617 [verify]). Related: `Anthro.Medicine.Mismatch`.

## Model (DEFINITION)

The body store `E` takes integer values. Each period the environment pushes it up or down
by one unit with probability `1/2` each. At or below the lower intervention point `L` a
downward push is resisted with probability `β_L`; at or above the upper point `U` an upward
push is resisted with probability `β_U`. A resisted push leaves the store where it is.
Strong lower and weak upper defence means `β_U < β_L`.

The law of the store is represented by expectations: from an initial finite distribution
(weights `w ≥ 0` on a finite set `S`), the expectation of `f` after `t` periods is
`law t f = ∑_{E ∈ S} w E · (Kᵗ f)(E)`, where `K` is the one-period transition operator on
functions. `mean t` is the expected store; `probLe t L` and `probGe t U` are the
probabilities of being in the defended regions `E ≤ L` and `E ≥ U`.

## Main results

* `K_const` (PROVED): `K` fixes constants, so total mass is conserved.
* `K_id_sub` (PROVED): the one-period expected change from store `E` is
  `(β_L [E ≤ L] − β_U [E ≥ U]) / 2`.
* `drift_exact` (PROVED): `mean (t+1) − mean t = (β_L · probLe t L − β_U · probGe t U) / 2`.
* `mean_total` (PROVED): summing, `mean t − mean 0 = ½ ∑_{s<t} (β_L probLe s L − β_U probGe s U)`
  for any defence strengths.
* `ratchet` (PROVED-WEAKER): with no upper defence (`β_U = 0`, stronger than "weak") and
  `0 ≤ β_L ≤ 1`, the expected store never falls, and has risen by exactly
  `(β_L / 2) ∑_{s < t} probLe s L`. With `β_U > 0` monotonicity can fail (start at `U`).
* `ratchet_strict` (PROVED): if moreover `β_L > 0` and the initial law puts positive mass at
  or below `L`, the expected store rises strictly in the first period.
-/

namespace Anthro.Appetite.Ratchet

open Finset

/-- DEFINITION. One-period transition operator on functions of the store. -/
noncomputable def K (βL βU : ℝ) (L U : ℤ) (f : ℤ → ℝ) (E : ℤ) : ℝ :=
  (1 / 2) * (if U ≤ E then βU * f E + (1 - βU) * f (E + 1) else f (E + 1)) +
    (1 / 2) * (if E ≤ L then βL * f E + (1 - βL) * f (E - 1) else f (E - 1))

/-- DEFINITION. Expectation of `f` after `t` periods from weights `w` on `S`. -/
noncomputable def law (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ)
    (f : ℤ → ℝ) : ℝ :=
  ∑ E ∈ S, w E * (K βL βU L U)^[t] f E

/-- DEFINITION. Expected store after `t` periods. -/
noncomputable def mean (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ) : ℝ :=
  law βL βU L U S w t (fun E => (E : ℝ))

/-- DEFINITION. Probability of being at or below `L` after `t` periods. -/
noncomputable def probLe (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ) : ℝ :=
  law βL βU L U S w t (fun E => if E ≤ L then 1 else 0)

/-- DEFINITION. Probability of being at or above `U` after `t` periods. -/
noncomputable def probGe (βL βU : ℝ) (L U : ℤ) (S : Finset ℤ) (w : ℤ → ℝ) (t : ℕ) : ℝ :=
  law βL βU L U S w t (fun E => if U ≤ E then 1 else 0)

variable {βL βU : ℝ} {L U : ℤ} {S : Finset ℤ} {w : ℤ → ℝ}

/-- PROVED (helper). `K` fixes constants. -/
theorem K_const (c : ℝ) : K βL βU L U (fun _ => c) = fun _ => c := by
  funext E; unfold K; split_ifs <;> ring

/-- PROVED (helper). The expected one-period change from `E`. -/
theorem K_id_sub (E : ℤ) :
    K βL βU L U (fun E => (E : ℝ)) E - E =
      (βL * (if E ≤ L then 1 else 0) - βU * (if U ≤ E then 1 else 0)) / 2 := by
  unfold K
  split_ifs <;> push_cast <;> ring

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

/-- PROVED. Exact drift: `mean (t+1) − mean t = (β_L probLe t L − β_U probGe t U)/2`. -/
theorem drift_exact (t : ℕ) :
    mean βL βU L U S w (t + 1) - mean βL βU L U S w t =
      (βL * probLe βL βU L U S w t - βU * probGe βL βU L U S w t) / 2 := by
  unfold mean probLe probGe
  rw [law_succ]
  have hK : K βL βU L U (fun E => (E : ℝ)) =
      fun E : ℤ => 1 * (E : ℝ) + 1 * ((βL / 2) * (if E ≤ L then 1 else 0) +
        (-(βU / 2)) * (if U ≤ E then 1 else 0)) := by
    funext E
    have := K_id_sub (βL := βL) (βU := βU) (L := L) (U := U) E
    linarith
  have hlin2 : ∀ f g : ℤ → ℝ, ∀ a b : ℝ,
      law βL βU L U S w t (fun E => a * f E + b * g E) =
        a * law βL βU L U S w t f + b * law βL βU L U S w t g :=
    fun f g a b => law_lin t a b f g
  rw [hK, hlin2, hlin2]
  ring

/-- PROVED. Total change: `mean t − mean 0 = ½ ∑_{s<t} (β_L probLe s L − β_U probGe s U)`. -/
theorem mean_total (t : ℕ) :
    mean βL βU L U S w t - mean βL βU L U S w 0 =
      ∑ s ∈ range t, (βL * probLe βL βU L U S w s - βU * probGe βL βU L U S w s) / 2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ← ih, ← drift_exact t]; ring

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

/-- PROVED (helper). The probability of the lower defended region is non-negative. -/
lemma probLe_nonneg (hw : ∀ E ∈ S, 0 ≤ w E) (hL0 : 0 ≤ βL) (hL1 : βL ≤ 1) (hU0 : 0 ≤ βU)
    (hU1 : βU ≤ 1) (t : ℕ) : 0 ≤ probLe βL βU L U S w t := by
  unfold probLe law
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

/-- PROVED-WEAKER (upper defence absent, `β_U = 0`, rather than weak). With `0 ≤ β_L ≤ 1`,
the expected store never falls, and `mean t − mean 0 = (β_L / 2) ∑_{s < t} probLe s L`. -/
theorem ratchet (hw : ∀ E ∈ S, 0 ≤ w E) (hL0 : 0 ≤ βL) (hL1 : βL ≤ 1) :
    Monotone (mean βL 0 L U S w) ∧
      ∀ t, mean βL 0 L U S w t - mean βL 0 L U S w 0 =
        βL / 2 * ∑ s ∈ range t, probLe βL 0 L U S w s := by
  have hstep : ∀ t, mean βL 0 L U S w (t + 1) - mean βL 0 L U S w t =
      βL / 2 * probLe βL 0 L U S w t := by
    intro t; rw [drift_exact]; ring
  refine ⟨monotone_nat_of_le_succ fun t => ?_, fun t => ?_⟩
  · have := hstep t
    have := mul_nonneg (div_nonneg hL0 zero_le_two)
      (probLe_nonneg (L := L) (U := U) hw hL0 hL1 le_rfl zero_le_one t)
    linarith
  · induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, mul_add, ← ih, ← hstep t]; ring

/-- PROVED. With `β_U = 0`, `β_L > 0` and positive initial mass at or below `L`, the expected
store rises strictly in the first period. -/
theorem ratchet_strict (hL : 0 < βL) (hpos : 0 < probLe βL 0 L U S w 0) :
    mean βL 0 L U S w 0 < mean βL 0 L U S w 1 := by
  have := drift_exact (βL := βL) (βU := 0) (L := L) (U := U) (S := S) (w := w) 0
  have := mul_pos hL hpos
  linarith

end Anthro.Appetite.Ratchet
