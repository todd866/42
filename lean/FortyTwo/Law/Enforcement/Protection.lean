/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Private protection where the state's reach is short

A stylised version of the private-protection argument of Gambetta (1993), *The Sicilian Mafia:
The Business of Private Protection* [verify]. Every actor is a person: traders, thieves, and one
protector who sells protection for a price `φ`.

* A trader with goods worth `L` loses them with probability `θ` if unprotected. The state's
  officers catch and restore with probability `p`, so the unprotected expected loss is
  `θ·(1 - p)·L`. Under the protector's protection the theft probability falls to `θ' ≤ θ`
  (DEFINITION).
* `buys_iff` (PROVED): the trader buys iff `φ ≤ (θ - θ')·(1 - p)·L`, the protected reduction in
  expected loss.
* `uniform_demand` (PROVED): with goods spread uniformly on `[0, Λ]`, the share of traders who buy
  at price `φ ∈ [0, a]` is `1 - φ / a`, where `a = (θ - θ')·(1 - p)·Λ`.
* `optimal_price`, `optimal_profit` (PROVED): a protector with cost `c ∈ [0, a]` per client
  maximises profit at `φ* = (a + c)/2`, earning `(a - c)²/(4a)`.
* `demand_deriv_p` (PROVED): at a fixed price, `∂ demand / ∂p = -φ / ((θ - θ')·Λ·(1 - p)²)`.
* `profit_deriv_p`, `profit_strictAnti_p` (PROVED): the protector's optimal profit has
  derivative `-(θ - θ')·Λ·(a² - c²)/(4a²)` in `p`, strictly negative while `c < a`: better
  state enforcement strictly lowers his income. `price_deriv_p`: his optimal price falls at rate
  `(θ - θ')·Λ / 2`.

Reading (THESIS): a protector has a standing material interest in keeping the state's detection
rate low, for instance by corrupting or intimidating its officers. The theorems show only the
direction and size of the incentive; whether and how he acts on it is not modelled.
-/

namespace FortyTwo.Law.Enforcement.Protection

open MeasureTheory Set

/-- **DEFINITION. Buying protection.** A trader with goods worth `L` buys at price `φ` iff the
protected expected loss plus the price is no more than the unprotected expected loss. -/
def Buys (θ θ' p L φ : ℝ) : Prop := θ' * (1 - p) * L + φ ≤ θ * (1 - p) * L

/-- **PROVED. Buy iff the reduction in expected loss covers the price.** -/
theorem buys_iff {θ θ' p L φ : ℝ} : Buys θ θ' p L φ ↔ φ ≤ (θ - θ') * (1 - p) * L := by
  unfold Buys; constructor <;> intro h <;> linarith

/-- **PROVED. Demand from uniformly spread goods.** With goods values spread uniformly on
`[0, Λ]` and `a = (θ - θ')(1 - p)Λ > 0`, the share of traders who buy at a price `φ ∈ [0, a]`
is `1 - φ/a`. -/
theorem uniform_demand {θ θ' p Λ φ : ℝ} (hΛ : 0 < Λ) (hk : 0 < (θ - θ') * (1 - p))
    (hφ0 : 0 ≤ φ) (hφa : φ ≤ (θ - θ') * (1 - p) * Λ) :
    (volume {L ∈ Icc 0 Λ | Buys θ θ' p L φ}).toReal / Λ =
      1 - φ / ((θ - θ') * (1 - p) * Λ) := by
  set k := (θ - θ') * (1 - p) with hkdef
  have hset : {L ∈ Icc 0 Λ | Buys θ θ' p L φ} = Icc (φ / k) Λ := by
    ext L
    simp only [mem_Icc, buys_iff, ← hkdef]
    rw [div_le_iff₀ hk]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, by linarith⟩
      nlinarith
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal]
  · field_simp
  · rw [sub_nonneg, div_le_iff₀ hk]; linarith

/-- **DEFINITION.** The protector's profit at price `φ` facing demand `1 - φ/a`, with cost `c` per client. -/
noncomputable def profit (a c φ : ℝ) : ℝ := (φ - c) * (1 - φ / a)

/-- **PROVED. The optimal price.** For `a > 0`, the profit at `φ* = (a + c)/2` exceeds the
profit at any other price by exactly `(φ - φ*)²/a`; so `φ*` is the unique maximiser. -/
theorem optimal_price {a c : ℝ} (ha : 0 < a) (φ : ℝ) :
    profit a c ((a + c) / 2) - profit a c φ = (φ - (a + c) / 2) ^ 2 / a := by
  unfold profit; field_simp; ring

/-- **PROVED. The optimal profit** is `(a - c)²/(4a)`. -/
theorem optimal_profit {a c : ℝ} (ha : 0 < a) :
    profit a c ((a + c) / 2) = (a - c) ^ 2 / (4 * a) := by
  unfold profit; field_simp; ring

/-- **PROVED. The optimal price is feasible** (`0 ≤ φ* ≤ a`) when `0 ≤ c ≤ a`. -/
theorem optimal_price_mem {a c : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) :
    0 ≤ (a + c) / 2 ∧ (a + c) / 2 ≤ a := by
  constructor <;> linarith

/-- **PROVED.** Helper: `d/dq [k(1 - q)] = -k`. -/
lemma lin_deriv (k p : ℝ) : HasDerivAt (fun q => k * (1 - q)) (-k) p := by
  have := ((hasDerivAt_id p).const_sub 1).const_mul k
  simpa using this

/-- **PROVED. Demand falls as state enforcement improves.** With `k = (θ - θ')Λ > 0`, `p < 1`
and a fixed price `φ`, the demand `1 - φ/(k(1 - p))` has derivative `-φ/(k(1 - p)²)` in `p`. -/
theorem demand_deriv_p {k φ p : ℝ} (hk : k ≠ 0) (hp : p ≠ 1) :
    HasDerivAt (fun q => 1 - φ / (k * (1 - q))) (-(φ / (k * (1 - p) ^ 2))) p := by
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hd : HasDerivAt (fun q => k * (1 - q)) (-k) p := by
    exact lin_deriv k p
  have := (hd.inv (mul_ne_zero hk h1p)).const_mul φ |>.const_sub 1
  convert this using 1
  · ext q; simp [div_eq_mul_inv]
  · field_simp

/-- **DEFINITION.** The protector's optimal profit as a function of the state's detection rate `p`, with
`a(p) = k(1 - p)`. -/
noncomputable def bestProfit (k c p : ℝ) : ℝ := (k * (1 - p) - c) ^ 2 / (4 * (k * (1 - p)))

/-- **PROVED. Exact derivative of the protector's income in state enforcement.** With
`a = k(1 - p) ≠ 0`, `d bestProfit / dp = -k(a² - c²)/(4a²)`. -/
theorem profit_deriv_p {k c p : ℝ} (ha : k * (1 - p) ≠ 0) :
    HasDerivAt (bestProfit k c)
      (-(k * ((k * (1 - p)) ^ 2 - c ^ 2) / (4 * (k * (1 - p)) ^ 2))) p := by
  have hd := lin_deriv k p
  have hN := (hd.sub_const c).fun_pow 2
  have hD := hd.const_mul 4
  have h4 : 4 * (k * (1 - p)) ≠ 0 := mul_ne_zero four_ne_zero ha
  have := hN.fun_div hD h4
  have hk : k ≠ 0 := left_ne_zero_of_mul ha
  have h1 : 1 - p ≠ 0 := right_ne_zero_of_mul ha
  unfold bestProfit
  convert this using 1
  field_simp
  ring

/-- **PROVED. The protector's income strictly falls as state enforcement improves**, at every
`p` where his margin is positive (`0 ≤ c < k(1 - p)`). -/
theorem profit_deriv_neg {k c p : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hca : c < k * (1 - p)) :
    -(k * ((k * (1 - p)) ^ 2 - c ^ 2) / (4 * (k * (1 - p)) ^ 2)) < 0 := by
  have ha : 0 < k * (1 - p) := lt_of_le_of_lt hc hca
  have : 0 < (k * (1 - p)) ^ 2 - c ^ 2 := by nlinarith
  have := div_pos (mul_pos hk this) (by positivity : (0 : ℝ) < 4 * (k * (1 - p)) ^ 2)
  linarith

/-- **PROVED. Monotone form.** On detection rates `p ≤ p'` with positive margin at `p'`
(`0 ≤ c < k(1 - p')`), the protector's optimal profit at `p'` is strictly lower whenever
`p < p'`. -/
theorem profit_strictAnti_p {k c p p' : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hpp : p < p')
    (hca : c < k * (1 - p')) : bestProfit k c p' < bestProfit k c p := by
  unfold bestProfit
  have ha' : 0 < k * (1 - p') := lt_of_le_of_lt hc hca
  have ha : k * (1 - p') < k * (1 - p) := by nlinarith
  set x := k * (1 - p)
  set y := k * (1 - p')
  have hy : 0 < y := ha'
  have hx : 0 < x := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- (y - c)² x < (x - c)² y  ⇔  (x - y)(xy - c²) > 0
  have : 0 < x * y - c ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr ha) this]

/-- **PROVED. The optimal price falls with state enforcement** at rate `k/2`:
`φ*(p) = (k(1 - p) + c)/2`. -/
theorem price_deriv_p (k c p : ℝ) :
    HasDerivAt (fun q => (k * (1 - q) + c) / 2) (-(k / 2)) p := by
  have hd : HasDerivAt (fun q => k * (1 - q)) (-k) p := by
    exact lin_deriv k p
  convert (hd.add_const c).div_const 2 using 1
  ring

end FortyTwo.Law.Enforcement.Protection
