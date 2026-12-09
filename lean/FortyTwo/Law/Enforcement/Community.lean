/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Reputation

/-!
# Community enforcement: multilateral against bilateral punishment

## Multilateral punishment lowers the honesty premium (after Greif 1993)

A. Greif (1993), "Contract Enforceability and Economic Institutions in Early Trade: The Maghribi
Traders' Coalition", *American Economic Review* 83(3), 525–548 [verify]. Merchants hire agents
overseas; an agent can embezzle. Under the coalition's multilateral punishment no merchant hires
an agent who cheated any one of them; under bilateral punishment only the cheated merchant refuses.
Greif's point is that the wage premium needed to keep agents honest is lower under multilateral
punishment. The model below is a stylised version, not Greif's own.

* An honest agent earns the premium `w ≥ 0` per period (over the outside option, `0`) and stays
  employed.
* An agent who cheats takes `α ≥ 0` in that period and is dismissed.
  * **Multilateral**: never hired again (continuation weight `0`).
  * **Bilateral**: each later period, while unemployed, rehired by some other merchant with
    probability `h`. The expected discount to the next hire is
    `∑_{k ≥ 0} δ^{k+1} (1-h)^k h = δh / (1 - δ(1-h))` (`rehireWeight_eq`, derived).

Results:

* `honest_iff_multilateral`: honesty is optimal among all plans iff `(1 - δ)·α ≤ w`.
* `honest_iff_bilateral`: honesty is optimal among all plans iff `(1 - δ + δh)·α ≤ w`.
* `premium_ratio`: the minimal premiums are `(1 - δ)α` and `(1 - δ + δh)α`; their ratio is
  `(1 - δ) / (1 - δ + δh)`, strictly below `1` when `α, δ, h > 0`.

Plans are indexed by hiring spells (see `Reputation`).

## Contagion with four people (after Kandori 1992): a witness, PROVED-WEAKER

M. Kandori (1992), "Social Norms and Community Enforcement", *Review of Economic Studies* 59(1),
63–80 [verify], shows that in a finite population randomly matched to play the prisoner's
dilemma, *contagion* (defect forever once anyone has defected against you) sustains cooperation for
patient enough players, under conditions on the stage payoffs. This section proves only a
four-person witness; the general case is in `FortyTwo.Law.Enforcement.Contagion`.

What is proved is the exact computation for four people matched in pairs uniformly at random
(three possible pairings, so a given pair meets with probability `1/3`), stage payoffs
`R = b` (both cooperate), `T = b + g` (defect on a cooperator), `P = 0` (both defect). If one
person defects once and then follows contagion, two are infected; each later period, with
probability `1/3` the two infected meet each other (payoff `0`, still two infected), and with
probability `2/3` each meets an uninfected person, defects on them (payoff `b + g`) and then
everyone is infected (payoff `0` forever).

* `contagion4_value`: that deviation is worth `(b + g)(3 + δ)/(3 - δ)`.
* `contagion4_unprofitable_iff`: it does not pay iff `(b + g)(3 + δ)(1 - δ) ≤ b(3 - δ)`.
* `contagion4_patient`: this holds whenever `δ ≥ 1 - b/(2(b + g))` (a sufficient bound, not the
  exact boundary).

Missing for Kandori's theorem: other deviations by the first defector (for instance, cooperating
with an uninfected partner to slow contagion) and the incentive of infected people to spread
contagion rather than return to cooperation. These are not checked; the four-person result is a
witness of the on-path calculation only. `FortyTwo.Law.Enforcement.Contagion` gives a uniform
on-path bound for every `N ≥ 2`, covering every behaviour of the first defector after the
defection, and the infected people's incentive.
-/

namespace FortyTwo.Law.Enforcement.Community

open FortyTwo.Law.Enforcement.Reputation

noncomputable section

/-! ### Greif: multilateral against bilateral punishment -/

/-- DEFINITION. The agent's keep-or-break problem: honest `(w, δ)`, cheat `(α, β)`. -/
def agent (w α δ β : ℝ) : Problem := ⟨w, δ, α, β⟩

/-- DEFINITION. Expected discount to rehiring, closed form. -/
def rehireWeight (δ h : ℝ) : ℝ := δ * h / (1 - δ * (1 - h))

/-- PROVED. The expected discount to rehiring when an unemployed agent is rehired with
probability `h` each period: `∑_{k} δ^{k+1} (1-h)^k h = δh / (1 - δ(1-h))`. -/
theorem rehireWeight_eq {δ h : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∑' k : ℕ, δ ^ (k + 1) * (1 - h) ^ k * h = rehireWeight δ h := by
  have hq0 : 0 ≤ δ * (1 - h) := mul_nonneg hδ0 (by linarith)
  have hq1 : δ * (1 - h) < 1 := by nlinarith
  have e : (fun k : ℕ => δ ^ (k + 1) * (1 - h) ^ k * h) = fun k => δ * h * (δ * (1 - h)) ^ k := by
    funext k; rw [mul_pow, pow_succ]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, rehireWeight, div_eq_mul_inv]

lemma rehireWeight_bounds {δ h : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hh0 : 0 ≤ h) :
    0 ≤ rehireWeight δ h ∧ rehireWeight δ h < 1 := by
  have hd : 0 < 1 - δ * (1 - h) := by nlinarith [mul_nonneg hδ0 hh0]
  refine ⟨div_nonneg (mul_nonneg hδ0 hh0) hd.le, ?_⟩
  rw [rehireWeight, div_lt_one hd]
  nlinarith

lemma one_sub_rehireWeight {δ h : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hh0 : 0 ≤ h) :
    1 - rehireWeight δ h = (1 - δ) / (1 - δ + δ * h) := by
  have hd : 0 < 1 - δ * (1 - h) := by nlinarith [mul_nonneg hδ0 hh0]
  have hd' : 1 - δ + δ * h = 1 - δ * (1 - h) := by ring
  rw [rehireWeight, hd']
  field_simp
  ring

/-- PROVED (general). With `w, α ≥ 0`, `0 ≤ δ < 1` and a cheat continuation weight `β ∈ [0, 1)`,
honesty is optimal among all plans iff `(1 - δ)·α ≤ (1 - β)·w`. -/
theorem honest_iff {w α δ β : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ plan, (agent w α δ β).value plan ≤ (agent w α δ β).value Problem.keepAlways) ↔
      (1 - δ) * α ≤ (1 - β) * w := by
  rw [Problem.keep_optimal_iff ⟨hw, hδ0, hδ1, hβ0, hβ1⟩]
  show α ≤ (1 - β) * (w / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  rw [← mul_div_assoc, le_div_iff₀ h1]
  constructor <;> intro h <;> linarith

/-- **PROVED. Multilateral punishment: the minimal premium is `(1 - δ)·α`.** -/
theorem honest_iff_multilateral {w α δ : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    (∀ plan, (agent w α δ 0).value plan ≤ (agent w α δ 0).value Problem.keepAlways) ↔
      (1 - δ) * α ≤ w := by
  rw [honest_iff hw hδ0 hδ1 le_rfl zero_lt_one, sub_zero, one_mul]

/-- **PROVED. Bilateral punishment with rehiring probability `h`: the minimal premium is
`(1 - δ + δh)·α`.** -/
theorem honest_iff_bilateral {w α δ h : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hh0 : 0 ≤ h) :
    (∀ plan, (agent w α δ (rehireWeight δ h)).value plan ≤
        (agent w α δ (rehireWeight δ h)).value Problem.keepAlways) ↔
      (1 - δ + δ * h) * α ≤ w := by
  obtain ⟨hb0, hb1⟩ := rehireWeight_bounds hδ0 hδ1 hh0
  rw [honest_iff hw hδ0 hδ1 hb0 hb1, one_sub_rehireWeight hδ0 hδ1 hh0]
  have hd : 0 < 1 - δ + δ * h := by nlinarith
  have h1 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **PROVED. The exact ratio.** The minimal multilateral premium is `(1 - δ)/(1 - δ + δh)` times
the minimal bilateral premium, and strictly smaller when `α, δ, h > 0`. -/
theorem premium_ratio {α δ h : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) :
    (1 - δ) * α = (1 - δ) / (1 - δ + δ * h) * ((1 - δ + δ * h) * α) ∧
      (1 - δ) * α < (1 - δ + δ * h) * α := by
  have hd : 0 < 1 - δ + δ * h := by nlinarith
  refine ⟨by field_simp, ?_⟩
  have : 0 < δ * h * α := by positivity
  nlinarith

/-! ### Kandori: four-person contagion, on-path witness -/

/-- DEFINITION. Discounted value of a payoff stream. -/
def dval (δ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' t, δ ^ t * x t

/-- DEFINITION. Expected payoffs to a person who defects once and then follows contagion among
four people matched uniformly in pairs (see module doc). -/
def contagion4 (b g : ℝ) : ℕ → ℝ
  | 0 => b + g
  | t + 1 => (3⁻¹ : ℝ) ^ t * (2 / 3) * (b + g)

/-- PROVED. That deviation is worth `(b + g)(3 + δ)/(3 - δ)`. -/
theorem contagion4_value {b g δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dval δ (contagion4 b g) = (b + g) * (3 + δ) / (3 - δ) := by
  have hq0 : 0 ≤ δ * 3⁻¹ := by positivity
  have hq1 : δ * 3⁻¹ < 1 := by linarith
  have hshift : ∀ t : ℕ, δ ^ (t + 1) * contagion4 b g (t + 1) =
      (2 / 3 * δ * (b + g)) * (δ * 3⁻¹) ^ t := by
    intro t
    show δ ^ (t + 1) * ((3⁻¹ : ℝ) ^ t * (2 / 3) * (b + g)) = _
    rw [mul_pow, pow_succ]
    ring
  have hs : Summable fun t : ℕ => δ ^ (t + 1) * contagion4 b g (t + 1) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 / 3 * δ * (b + g))).congr
      fun t => (hshift t).symm
  have e1 := tsum_eq_zero_add' (f := fun t => δ ^ t * contagion4 b g t) hs
  have e2 : ∑' t : ℕ, δ ^ (t + 1) * contagion4 b g (t + 1) =
      (2 / 3 * δ * (b + g)) * (1 - δ * 3⁻¹)⁻¹ := by
    rw [tsum_congr hshift, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  unfold dval
  rw [e1, e2]
  have e0 : δ ^ 0 * contagion4 b g 0 = b + g := by simp [contagion4]
  rw [e0]
  have h3 : (3 : ℝ) - δ ≠ 0 := by linarith
  have h3' : (1 : ℝ) - δ * 3⁻¹ = (3 - δ) / 3 := by ring
  rw [h3', inv_div, eq_div_iff h3]
  field_simp
  ring

/-- PROVED. Cooperating forever is worth `b/(1 - δ)`. -/
theorem coop_value {b δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dval δ (fun _ => b) = b / (1 - δ) := by
  rw [dval]
  simp_rw [mul_comm _ b]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]

/-- **PROVED-WEAKER (on-path witness for Kandori 1992).** Among four people, defecting once and
then following contagion does not pay iff `(b + g)(3 + δ)(1 - δ) ≤ b(3 - δ)`. -/
theorem contagion4_unprofitable_iff {b g δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dval δ (contagion4 b g) ≤ dval δ (fun _ => b) ↔ (b + g) * (3 + δ) * (1 - δ) ≤ b * (3 - δ) := by
  rw [contagion4_value hδ0 hδ1, coop_value hδ0 hδ1]
  have h1 : 0 < 1 - δ := by linarith
  have h3 : 0 < 3 - δ := by linarith
  rw [div_le_div_iff₀ h3 h1]

/-- PROVED. Patient enough people do not defect: with `b > 0`, `g ≥ 0`, the condition holds for
every `δ ∈ [1 - b/(2(b + g)), 1)`. -/
theorem contagion4_patient {b g δ : ℝ} (hb : 0 < b) (hg : 0 ≤ g) (hδ1 : δ < 1)
    (hδ : 1 - b / (2 * (b + g)) ≤ δ) :
    (b + g) * (3 + δ) * (1 - δ) ≤ b * (3 - δ) := by
  have hbg : 0 < b + g := by linarith
  have h : (1 - δ) * (2 * (b + g)) ≤ b := by
    have := (sub_le_comm.1 hδ)
    rwa [le_div_iff₀ (by positivity)] at this
  have h1 : 0 ≤ 1 - δ := by linarith
  have hδ0 : 0 ≤ δ := by
    have : b / (2 * (b + g)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  nlinarith

end

end FortyTwo.Law.Enforcement.Community
