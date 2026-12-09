/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.ForceOfSelection

/-!
# The declining force of selection on mortality (Medawar; Hamilton)

Medawar (1952, *An unsolved problem of biology*, H. K. Lewis [verify]); Hamilton (1966,
*The moulding of senescence by natural selection*, Journal of Theoretical Biology 12, 12–45
[verify]).

Discrete age structure as in `Anthro.LifeHistory.ForceOfSelection`: index `x` stands for age
`x + 1`, survivorship is `l x = ∏_{k ≤ x} p k`, net maternity is `m x = l x * b x`, and raising
log survival at transition `j` by `h` multiplies `m x` by `e^h` for every `x ≥ j`. That module
proves Hamilton's sensitivity `d r / d h = force m j` (`hasDerivAt_root_perturb`), that the
force is non-increasing in `j`, and that it is zero once no net fecundity remains.

## Main results (new here)

* `hasDerivAt_root_mortality` (PROVED): raising the mortality hazard at transition `j` by `δ`
  (survival multiplied by `e^{-δ}`) changes `r` at rate `−force m j`. Hamilton's gradient
  `∂r/∂μ` is therefore negative, and the statements below are about its magnitude.
* `force_before_first` (PROVED): at every transition up to and including the first index
  with net fecundity, the force equals `1 / T`, where `T = ∑ₓ (x+1) m x e^{-r(x+1)}` is the
  generation-time sum.
* `force_strict_drop` (PROVED): the force falls strictly across every index with positive
  net fecundity: `j ≤ x < k` and `m x > 0` give `force m k < force m j`.
* `hamilton_bridge` (BRIDGE, Hamilton 1966, discrete Euler–Lotka form): for survivorship built
  from survival probabilities and fecundity zero before index `α` and after index `ω`, the
  magnitude of `∂r/∂μ` is `1/T` at every transition up to `α`, non-increasing in age, and
  zero at every transition after `ω`.
-/

namespace Anthro.Ageing.Hamilton

open Finset Real Anthro.LifeHistory.EulerLotka Anthro.LifeHistory.ForceOfSelection

noncomputable section

variable {n : ℕ}

/-- PROVED. Raising the mortality hazard at transition `j` by `δ` changes the root at rate
`−force m j`. -/
theorem hasDerivAt_root_mortality {m : Fin n → ℝ} (hm : Admissible m) (j : Fin n) :
    HasDerivAt (fun δ => root (perturb m j (-δ))) (-force m j) 0 := by
  have hf : HasDerivAt (fun h => root (perturb m j h)) (force m j) (-(0 : ℝ)) := by
    rw [neg_zero]; exact hasDerivAt_root_perturb hm j
  have := hf.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  simpa [Function.comp_def] using this

/-- PROVED (helper). If there is no net fecundity before index `j`, the discounted tail from
`j` is the whole Euler–Lotka sum. -/
lemma tailDisc_eq_lotka {m : Fin n → ℝ} {j : Fin n} (h0 : ∀ x, x < j → m x = 0) (r : ℝ) :
    tailDisc m j r = lotka m r := by
  unfold tailDisc lotka
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : j ≤ x
  · rw [if_pos hx]
  · rw [if_neg hx, h0 x (not_le.mp hx)]

/-- PROVED. Up to the first index with net fecundity, the force equals `1 / T`. -/
theorem force_before_first {m : Fin n → ℝ} (hm : Admissible m) {j : Fin n}
    (h0 : ∀ x, x < j → m x = 0) : force m j = 1 / genTime m (root m) := by
  unfold force
  rw [tailDisc_eq_lotka h0, lotka_root hm]

/-- PROVED. The force falls strictly across every index with positive net fecundity. -/
theorem force_strict_drop {m : Fin n → ℝ} (hm : Admissible m) {j k x : Fin n} (hjx : j ≤ x)
    (hxk : x < k) (hx : 0 < m x) : force m k < force m j := by
  unfold force
  refine div_lt_div_of_pos_right ?_ (genTime_pos hm _)
  set r := root m
  have hdiff : tailDisc m j r - tailDisc m k r =
      ∑ y : Fin n, (if j ≤ y ∧ ¬ k ≤ y then m y else 0) * exp (-(r * ((y : ℝ) + 1))) := by
    unfold tailDisc
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hk : k ≤ y
    · have hj : j ≤ y := hjx.trans (hxk.le.trans hk)
      simp [hk, hj]
    · by_cases hj : j ≤ y <;> simp [hk, hj]
  have hpos : 0 < ∑ y : Fin n, (if j ≤ y ∧ ¬ k ≤ y then m y else 0) *
      exp (-(r * ((y : ℝ) + 1))) := by
    apply sum_pos' (fun y _ => mul_nonneg (by split_ifs; exacts [hm.nonneg y, le_rfl])
      (exp_pos _).le)
    exact ⟨x, mem_univ _, by rw [if_pos ⟨hjx, not_le.mpr hxk⟩]; exact mul_pos hx (exp_pos _)⟩
  linarith

/-- BRIDGE (Hamilton 1966, discrete Euler–Lotka form). Survivorship from survival
probabilities `p`, fecundity `b` zero before index `α` and after index `ω`, admissible net
maternity `m = l · b`. Then (i) the root responds to mortality at transition `j` at rate
`−force m j`; (ii) the force is `1/T` at every transition `j ≤ α`; (iii) it is
non-increasing in `j`; (iv) it is zero at every transition `j > ω`. -/
theorem hamilton_bridge {p b : Fin n → ℝ} {α ω : Fin n}
    (hm : Admissible (fun x => survivorship p x * b x))
    (hα : ∀ x, x < α → b x = 0) (hω : ∀ x, ω < x → b x = 0) :
    let m := fun x => survivorship p x * b x
    (∀ j, HasDerivAt (fun δ => root (perturb m j (-δ))) (-force m j) 0) ∧
      (∀ j, j ≤ α → force m j = 1 / genTime m (root m)) ∧
      (∀ j k, j ≤ k → force m k ≤ force m j) ∧
      (∀ j, ω < j → force m j = 0) := by
  intro m
  refine ⟨fun j => hasDerivAt_root_mortality hm j, fun j hj => ?_,
    fun j k hjk => force_antitone hm hjk, fun j hj => ?_⟩
  · exact force_before_first hm fun x hx => by
      show survivorship p x * b x = 0
      rw [hα x (lt_of_lt_of_le hx hj), mul_zero]
  · exact force_eq_zero_of fun x hx => by
      show survivorship p x * b x = 0
      rw [hω x (lt_of_lt_of_le hj hx), mul_zero]

end

end Anthro.Ageing.Hamilton
