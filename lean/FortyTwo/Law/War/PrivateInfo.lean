/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Private information and the risk–return trade-off

After Fearon (1995) [verify], stylised. Leader 1 makes a take-it-or-leave-it demand `x` (keeping
`x`, offering `1 - x`). Leader 2's cost of war `c₂` is private: `c_H` with probability `q`, `c_L`
with probability `1 - q`, `0 ≤ c_L < c_H`, `0 < q < 1` (DEFINITION). Leader 2 accepts iff
`1 - x ≥ 1 - p - c₂`, i.e. `x ≤ p + c₂` (ties accept). If refused, they fight and leader 1 gets
`p - c₁`.

* `payoff`, `warProb` (DEFINITION): leader 1's expected payoff from demand `x` and the
  probability of war.
* `payoff_le_max` (PROVED): no demand beats the better of the *safe* demand `p + c_L` (accepted by
  both types, payoff `p + c_L`) and the *risky* demand `p + c_H` (accepted only by the high-cost
  type, payoff `q(p + c_H) + (1 - q)(p - c₁)`).
* `risky_better_iff` (PROVED): the risky demand is strictly better iff
  `q(c_H - c_L) > (1 - q)(c_L + c₁)`: the gain on the high-cost type against the expected loss
  of fighting the low-cost one.
* `optimal_war_iff` (PROVED): with `0 < q < 1`, `c₁, c_L ≥ 0`, `c_L < c_H`, every optimal demand
  carries a positive probability of war iff that condition holds. (The value of that probability
  is not part of the statement.)
* `bluff_pays` (ILLUSTRATION, algebra): `1 - (p + c_H) < 1 - (p + c_L)` when `c_L < c_H`. Reading
  (THESIS): this is the incentive to misrepresent that makes a claim of low cost not credible;
  beliefs are not in the statement.
-/

namespace FortyTwo.Law.War.PrivateInfo

open Classical in
/-- **DEFINITION. Leader 1's expected payoff from demand `x`.** -/
noncomputable def payoff (p c₁ cL cH q x : ℝ) : ℝ :=
  q * (if x ≤ p + cH then x else p - c₁) + (1 - q) * (if x ≤ p + cL then x else p - c₁)

open Classical in
/-- **DEFINITION. The probability of war under demand `x`.** -/
noncomputable def warProb (p cL cH q x : ℝ) : ℝ :=
  q * (if x ≤ p + cH then 0 else 1) + (1 - q) * (if x ≤ p + cL then 0 else 1)

/-- **PROVED. Safe and risky payoffs.** -/
theorem payoff_safe {p c₁ cL cH q : ℝ} (h : cL < cH) :
    payoff p c₁ cL cH q (p + cL) = p + cL := by
  unfold payoff
  have : p + cL ≤ p + cH := by linarith
  simp only [this, le_refl, ite_true]; ring

/-- **PROVED.** -/
theorem payoff_risky {p c₁ cL cH q : ℝ} (h : cL < cH) :
    payoff p c₁ cL cH q (p + cH) = q * (p + cH) + (1 - q) * (p - c₁) := by
  unfold payoff
  have : ¬ p + cH ≤ p + cL := by linarith
  simp only [le_refl, ite_true, this, ite_false]

/-- **PROVED. The best demand is safe or risky.** With `q ∈ [0, 1]`, `c₁, c_L ≥ 0`, `c_L < c_H`,
every demand earns at most `max (p + c_L) (q(p + c_H) + (1 - q)(p - c₁))`. -/
theorem payoff_le_max {p c₁ cL cH q : ℝ} (hc₁ : 0 ≤ c₁) (hcL : 0 ≤ cL) (h : cL < cH)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ℝ) :
    payoff p c₁ cL cH q x ≤ max (p + cL) (q * (p + cH) + (1 - q) * (p - c₁)) := by
  have h1 : 0 ≤ 1 - q := by linarith
  unfold payoff
  split_ifs with hH hL hL
  · apply le_max_of_le_left; nlinarith
  · apply le_max_of_le_right
    have := mul_le_mul_of_nonneg_left hH hq0
    linarith
  · exact absurd (by linarith : x ≤ p + cH) hH
  · apply le_max_of_le_right
    nlinarith

/-- **PROVED. The risk–return trade-off.** The risky demand earns strictly more than the safe one
iff `q(c_H - c_L) > (1 - q)(c_L + c₁)`. -/
theorem risky_better_iff {p c₁ cL cH q : ℝ} :
    p + cL < q * (p + cH) + (1 - q) * (p - c₁) ↔ (1 - q) * (cL + c₁) < q * (cH - cL) := by
  constructor <;> intro h <;> nlinarith

/-- **PROVED. War on the optimal path.** With `0 < q < 1`, `c₁, c_L ≥ 0`, `c_L < c_H`: every
demand that maximises leader 1's payoff has positive war probability iff
`(1 - q)(c_L + c₁) < q(c_H - c_L)`. -/
theorem optimal_war_iff {p c₁ cL cH q : ℝ} (hc₁ : 0 ≤ c₁) (hcL : 0 ≤ cL) (h : cL < cH)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ x, (∀ y, payoff p c₁ cL cH q y ≤ payoff p c₁ cL cH q x) → 0 < warProb p cL cH q x) ↔
      (1 - q) * (cL + c₁) < q * (cH - cL) := by
  have h1 : 0 < 1 - q := by linarith
  constructor
  · intro hall
    by_contra hnot
    rw [← risky_better_iff (p := p), not_lt] at hnot
    -- the safe demand is optimal and has no war
    have hopt : ∀ y, payoff p c₁ cL cH q y ≤ payoff p c₁ cL cH q (p + cL) := by
      intro y
      rw [payoff_safe h]
      have := payoff_le_max (p := p) hc₁ hcL h hq0.le hq1.le y
      rwa [max_eq_left hnot] at this
    have := hall _ hopt
    unfold warProb at this
    have : p + cL ≤ p + cH := by linarith
    simp_all
  · intro hcond x hx
    rw [← risky_better_iff (p := p)] at hcond
    have hxr := hx (p + cH)
    rw [payoff_risky h] at hxr
    -- an optimal demand earns strictly more than the safe payoff, so it exceeds `p + c_L`
    have hgt : ¬ x ≤ p + cL := by
      intro hle
      unfold payoff at hxr
      have : x ≤ p + cH := by linarith
      simp only [this, hle, ite_true] at hxr
      nlinarith
    unfold warProb
    simp only [hgt, ite_false]
    split_ifs <;> nlinarith

/-- **ILLUSTRATION (algebra).** `1 - (p + c_H) < 1 - (p + c_L)` when `c_L < c_H`: the low-cost
terms are worth more to leader 2 than the high-cost terms. Reading it as the incentive to
misrepresent is THESIS; beliefs are not modelled. -/
theorem bluff_pays {p cL cH : ℝ} (h : cL < cH) : 1 - (p + cH) < 1 - (p + cL) := by linarith

end FortyTwo.Law.War.PrivateInfo
