/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Rank-order tournaments (Lazear and Rosen 1981)

Two workers (persons) compete for a promotion set by the owners or managers who employ them.
Worker `i` chooses effort `e_i` at cost `c(e_i)`; her measured output is `e_i` plus a random
component. The higher output wins the prize `W₁`, the other gets `W₂`; the spread is
`Δ = W₁ - W₂`. Worker `i` wins when the *outcome difference* `ξ` (rival's random component
minus her own) falls below `e_i - e_j`; `G` is the distribution function of `ξ` and `g = G'` its
density. Her expected payoff is `W₂ + Δ G(e_i - e_j) - c(e_i)`. A unit of output is worth `p`
to the employer, so efficient effort solves `c'(e*) = p`.

## Main results

* `symmetric_foc`: at a symmetric equilibrium with interior effort `e₀`, `Δ g(0) = c'(e₀)`.
* `efficient_spread` (BRIDGE, Lazear and Rosen 1981): if the symmetric equilibrium effort is the
  efficient effort `e*`, the spread is `Δ = c'(e*)/g(0)`, marginal cost over the density of the
  outcome difference at `0`. (A necessary condition; sufficiency needs the second-order
  conditions, checked in the example below.)
* `uniform_tournament`: for an outcome difference uniform on `[-s, s]` (density `1/(2s)` at `0`,
  `uniformCDF_hasDerivAt`) and cost `k e²/2`, the spread `Δ = 2 s p = c'(e*)/g(0)` makes the
  efficient effort `e* = p/k` a best response to itself among all efforts `e ≥ 0`, provided
  `e* ≤ 2s`; for `e* > 2s` a worker does better by dropping out (`uniform_dropout`).

Contests for a prize by lottery shares, as in Tullock's rent-seeking model of elite competition
(`Unification.Anthro.States.EliteContest`, states branch), are the other classical contest
technology; here the prize goes to the higher measured output.

## References

* E. P. Lazear and S. Rosen (1981), "Rank-order tournaments as optimum labor contracts",
  *Journal of Political Economy* 89(5), 841–864.
-/

namespace FortyTwo.Economics.Tournament

/-- DEFINITION. Worker `i`'s expected payoff. -/
noncomputable def payoff (G c : ℝ → ℝ) (W₂ Δ eⱼ e : ℝ) : ℝ := W₂ + Δ * G (e - eⱼ) - c e

/-- PROVED. First-order condition at a symmetric equilibrium: if `G` has density `g₀` at `0`,
`c` has derivative `c'` at `e₀`, and `e₀` is a local maximum of a worker's payoff when her rival
also exerts `e₀`, then `Δ g₀ = c'`. -/
theorem symmetric_foc {G c : ℝ → ℝ} {W₂ Δ e₀ g₀ c' : ℝ} (hG : HasDerivAt G g₀ 0)
    (hc : HasDerivAt c c' e₀) (hmax : IsLocalMax (payoff G c W₂ Δ e₀) e₀) :
    Δ * g₀ = c' := by
  have hG' : HasDerivAt (fun e => G (e - e₀)) g₀ e₀ := by
    have hG0 : HasDerivAt G g₀ (e₀ - e₀) := by simpa using hG
    exact hG0.comp_sub_const e₀ e₀
  have hd : HasDerivAt (payoff G c W₂ Δ e₀) (Δ * g₀ - c') e₀ := by
    unfold payoff
    exact ((hG'.const_mul Δ).const_add W₂).sub hc
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- BRIDGE (Lazear and Rosen 1981, necessary condition). If the efficient effort `e*`
(`c'(e*) = p`) is a symmetric equilibrium effort and the outcome difference has positive
density `g₀` at `0`, then the prize spread is `Δ = c'(e*)/g₀ = p/g₀`. -/
theorem efficient_spread {G c : ℝ → ℝ} {W₂ Δ eStar g₀ p : ℝ} (hg : 0 < g₀)
    (hG : HasDerivAt G g₀ 0) (hc : HasDerivAt c p eStar)
    (hmax : IsLocalMax (payoff G c W₂ Δ eStar) eStar) :
    Δ = p / g₀ := by
  have := symmetric_foc hG hc hmax
  field_simp; linarith

/-! ### Example: a uniform outcome difference and quadratic cost -/

/-- DEFINITION. Distribution function of an outcome difference uniform on `[-s, s]`. -/
noncomputable def uniformCDF (s d : ℝ) : ℝ := max 0 (min 1 ((d + s) / (2 * s)))

/-- PROVED. The uniform outcome difference has density `1/(2s)` at `0`. -/
theorem uniformCDF_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (uniformCDF s) (1 / (2 * s)) 0 := by
  have hlin : HasDerivAt (fun d : ℝ => (d + s) / (2 * s)) (1 / (2 * s)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).add_const s).div_const (2 * s)
    simpa using this
  refine hlin.congr_of_eventuallyEq ?_
  have : Set.Ioo (-s) s ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hs
  filter_upwards [this] with d hd
  obtain ⟨h1, h2⟩ := hd
  have hle : (d + s) / (2 * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hge : 0 ≤ (d + s) / (2 * s) := div_nonneg (by linarith) (by linarith)
  unfold uniformCDF
  rw [min_eq_right hle, max_eq_right hge]

/-- PROVED. With an outcome difference uniform on `[-s, s]`, cost `k e²/2` and spread
`Δ = 2 s p = c'(e*)/g(0)`, the efficient effort `e* = p/k` is a best response to itself among
all efforts `e ≥ 0`, provided `e* ≤ 2 s`. -/
theorem uniform_tournament {s k p W₂ : ℝ} (hs : 0 < s) (hk : 0 < k) (hp : 0 ≤ p)
    (hdrop : p / k ≤ 2 * s) (e : ℝ) (he : 0 ≤ e) :
    payoff (uniformCDF s) (fun x => k * x ^ 2 / 2) W₂ (2 * s * p) (p / k) e ≤
      payoff (uniformCDF s) (fun x => k * x ^ 2 / 2) W₂ (2 * s * p) (p / k) (p / k) := by
  set t := p / k with ht
  have hpk : p = k * t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg hp hk.le
  unfold payoff uniformCDF
  have hs2 : 0 < 2 * s := by linarith
  -- value at `t`
  have hmid : max 0 (min 1 ((t - t + s) / (2 * s))) = 1 / 2 := by
    rw [show (t - t + s) / (2 * s) = 1 / 2 by field_simp; ring]
    norm_num
  rw [hmid]
  rcases le_or_gt (e - t) (-s) with h1 | h1
  · -- dropped out of contention: never wins
    have : (e - t + s) / (2 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs2.le
    rw [min_eq_right (by linarith), max_eq_left this, hpk]
    nlinarith [mul_le_mul_of_nonneg_left he he]
  rcases le_or_gt (e - t) s with h2 | h2
  · have hle : (e - t + s) / (2 * s) ≤ 1 := by rw [div_le_one hs2]; linarith
    have hge : 0 ≤ (e - t + s) / (2 * s) := div_nonneg (by linarith) hs2.le
    rw [min_eq_right hle, max_eq_right hge, hpk]
    have : 2 * s * (k * t) * ((e - t + s) / (2 * s)) = k * t * (e - t + s) := by
      field_simp
    rw [this]
    nlinarith [sq_nonneg (e - t)]
  · have : 1 ≤ (e - t + s) / (2 * s) := by rw [le_div_iff₀ hs2]; linarith
    rw [min_eq_left this, max_eq_right (by norm_num), hpk]
    beta_reduce
    have hsq : (t + s) ^ 2 < e ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hsq hk, mul_pos hk hs]

/-- PROVED. When the efficient effort exceeds `2 s`, the spread `2 s p` does not sustain it:
exerting no effort beats it. -/
theorem uniform_dropout {s k p W₂ : ℝ} (hs : 0 < s) (hk : 0 < k) (hdrop : 2 * s < p / k) :
    payoff (uniformCDF s) (fun x => k * x ^ 2 / 2) W₂ (2 * s * p) (p / k) (p / k) <
      payoff (uniformCDF s) (fun x => k * x ^ 2 / 2) W₂ (2 * s * p) (p / k) 0 := by
  set t := p / k with ht
  have hpk : p = k * t := by rw [ht]; field_simp
  unfold payoff uniformCDF
  have hs2 : 0 < 2 * s := by linarith
  have hmid : max 0 (min 1 ((t - t + s) / (2 * s))) = 1 / 2 := by
    rw [show (t - t + s) / (2 * s) = 1 / 2 by field_simp; ring]
    norm_num
  have hz : (0 - t + s) / (2 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs2.le
  rw [hmid, min_eq_right (by linarith), max_eq_left hz, hpk]
  nlinarith [mul_pos hk (show 0 < t - 2 * s by linarith), mul_pos hk hs]

end FortyTwo.Economics.Tournament
