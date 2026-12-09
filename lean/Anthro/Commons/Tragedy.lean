/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The tragedy of the commons

H. S. Gordon (1954), "The economic theory of a common-property resource: the fishery",
*Journal of Political Economy* 62(2):124–142, doi 10.1086/257497; G. Hardin (1968), "The tragedy
of the commons", *Science* 162(3859):1243–1248, doi 10.1126/science.162.3859.1243.

`n` individuals harvest a common-pool resource (a fishing ground, a pasture). Individual `i`
puts in effort `e i ≥ 0`; total effort is `E`. The resource yields `Y(E) = E·A(E)` in total,
where `A(E)` is the average product per unit effort, and each individual receives a share of the
yield proportional to effort, `e i · A(E)`. Effort costs `c` per unit. Rent is total yield minus
total cost, `E·(A(E) - c)`.

## General concave yield (`nash_total_exceeds_optimum`)

Assume `A` is differentiable with `A' < 0` at the equilibrium total, and the marginal product
`M(E) = A(E) + E·A'(E)` is nonincreasing (concave total yield). If `n ≥ 2` individuals each put
in `e > 0` and nobody gains by changing effort (a symmetric Nash equilibrium), and `E*` maximises
rent, then `n·e > E*`: the commons is over-harvested. `linear_witness` proves the linear-model
overuse inequality by applying this theorem; its hypotheses are discharged inside that proof.

## Linear average product (`A(E) = a - b·E`; write `K = a - c > 0`, `b > 0`)

* Unique symmetric Nash effort `K/((n+1)·b) > 0` per person, among efforts `x ≥ 0`
  (`linear_nash`, `linear_nash_unique`).
* Nash total `= n/(n+1)` of the open-access level `K/b`; the social optimum is `1/2` of it
  (`linear_nash_total`, `linear_optimum`). Rent is zero at total effort `K/b`
  (`open_access_zero_rent`, DEFINITION: immediate from `linRent`).
* Nash total exceeds the optimum iff `n ≥ 2` (`linear_overuse`).
* Rent at the Nash equilibrium is `4n/(n+1)²` of the maximal rent (`linear_rent_ratio`); as
  `n → ∞` it tends to `0` and Nash total effort tends to the open-access level
  (`rent_dissipation`, `nash_total_tendsto_open_access`).

The linear-model results are classical results re-proved here (status BRIDGE in
`docs/COMMONS.md`). The general `n`-user Nash comparison `nash_total_exceeds_optimum` is a
finite-`n` game-theoretic version of Gordon's open-access argument, not Gordon's own statement,
and is labelled PROVED; `rent_dissipation` is the result that matches the open-access limit.
-/

namespace Unification.Anthro.Commons

open Filter Topology

noncomputable section

/-! ## General concave yield -/

section General

variable {A A' : ℝ → ℝ} {c : ℝ}

/-- An individual's payoff from effort `x` when the others put in `others` in total. -/
def payoff (A : ℝ → ℝ) (c x others : ℝ) : ℝ := x * (A (x + others) - c)

/-- Total rent at total effort `E`. -/
def rent (A : ℝ → ℝ) (c E : ℝ) : ℝ := E * (A E - c)

/-- **Over-harvesting with concave yield.** Hypotheses: `A` has derivative `A'` everywhere,
`A'(n·e) < 0`, the marginal product `A(E) + E·A'(E)` is nonincreasing, `n ≥ 2`, `e > 0`;
the symmetric profile with effort `e` is a Nash equilibrium (no individual gains by any other
effort `x ≥ 0`); `E*` maximises rent. Conclusion: `E* < n·e`. -/
theorem nash_total_exceeds_optimum (hA : ∀ E, HasDerivAt A (A' E) E)
    (hM : Antitone fun E => A E + E * A' E) {n : ℕ} (hn : 2 ≤ n) {e Estar : ℝ} (he : 0 < e)
    (hneg : A' (n * e) < 0)
    (hnash : ∀ x, 0 ≤ x → payoff A c x ((n - 1 : ℝ) * e) ≤ payoff A c e ((n - 1 : ℝ) * e))
    (hopt : ∀ E, rent A c E ≤ rent A c Estar) :
    Estar < n * e := by
  -- first-order condition of the individual
  have hsum : e + ((n - 1 : ℝ) * e) = n * e := by ring
  have hf : HasDerivAt (fun x => payoff A c x ((n - 1 : ℝ) * e))
      ((A (n * e) - c) + e * A' (n * e)) e := by
    have h1 : HasDerivAt (fun x => x + (n - 1 : ℝ) * e) 1 e := (hasDerivAt_id e).add_const _
    have h2 := (hA (e + (n - 1 : ℝ) * e)).comp e h1
    rw [hsum] at h2
    have h3 := (hasDerivAt_id' e).mul (h2.sub_const c)
    exact h3.congr_deriv (by
      show (1 : ℝ) * (A (e + (n - 1 : ℝ) * e) - c) + e * (A' (n * e) * 1) = _
      rw [hsum]; ring)
  have hloc : IsLocalMax (fun x => payoff A c x ((n - 1 : ℝ) * e)) e := by
    filter_upwards [Ioi_mem_nhds he] with x hx
    exact hnash x (le_of_lt hx)
  have hfoc := hloc.hasDerivAt_eq_zero hf
  -- first-order condition of the planner
  have hr : HasDerivAt (rent A c) ((A Estar - c) + Estar * A' Estar) Estar := by
    have := (hasDerivAt_id' Estar).mul ((hA Estar).sub_const c)
    exact this.congr_deriv (by ring)
  have hfoc' := (IsLocalMax.hasDerivAt_eq_zero
    (Filter.Eventually.of_forall fun E => hopt E) hr)
  -- compare marginal products
  have hlt : A (n * e) + (n * e) * A' (n * e) < A Estar + Estar * A' Estar := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n * e) * A' (n * e) < e * A' (n * e) := by
      have : e < n * e := by nlinarith
      exact mul_lt_mul_of_neg_right this hneg
    linarith
  by_contra hge
  push Not at hge
  have := hM hge
  linarith

end General

/-! ## Linear average product -/

section Linear

variable {K b : ℝ}

/-- Payoff with `A(E) = a - b·E`, written with `K = a - c`. -/
def linPayoff (K b x others : ℝ) : ℝ := x * (K - b * (x + others))

/-- Rent with linear average product. -/
def linRent (K b E : ℝ) : ℝ := E * (K - b * E)

/-- DEFINITION (unpacks `payoff`, `rent`). `linPayoff` and `linRent` are the general payoff and
rent with `A(E) = a - b·E`, `K = a - c`. -/
theorem linPayoff_eq (a b c x others : ℝ) :
    payoff (fun E => a - b * E) c x others = linPayoff (a - c) b x others ∧
      rent (fun E => a - b * E) c x = linRent (a - c) b x := by
  constructor
  · simp only [payoff, linPayoff]; ring
  · simp only [rent, linRent]; ring

/-- **Symmetric Nash effort.** With `K > 0` and `b > 0`, effort `K/((n+1)b)` is positive, and
the symmetric profile with that effort is a Nash equilibrium of the game with efforts `x ≥ 0`:
no individual gains by any other nonnegative effort. -/
theorem linear_nash (hK : 0 < K) (hb : 0 < b) (n : ℕ) :
    0 < K / ((n + 1) * b) ∧ ∀ x, 0 ≤ x →
    linPayoff K b x ((n - 1 : ℝ) * (K / ((n + 1) * b))) ≤
      linPayoff K b (K / ((n + 1) * b)) ((n - 1 : ℝ) * (K / ((n + 1) * b))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by positivity, fun x _ => ?_⟩
  set e := K / ((n + 1) * b) with he
  have hKe : K = (n + 1) * b * e := by rw [he]; field_simp
  unfold linPayoff
  rw [hKe]
  nlinarith [mul_nonneg hb.le (sq_nonneg (x - e))]

/-- **Uniqueness.** With `K > 0` and `b > 0`, if a symmetric profile with effort `e ≥ 0` is a Nash
equilibrium of the game with efforts `x ≥ 0`, then `e = K/((n+1)b)`. -/
theorem linear_nash_unique (hK : 0 < K) (hb : 0 < b) (n : ℕ) {e : ℝ} (he0 : 0 ≤ e)
    (hnash : ∀ x, 0 ≤ x →
      linPayoff K b x ((n - 1 : ℝ) * e) ≤ linPayoff K b e ((n - 1 : ℝ) * e)) :
    e = K / ((n + 1) * b) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set br := (K - b * ((n - 1 : ℝ) * e)) / (2 * b) with hbr
  have hbr2 : br * (2 * b) = K - b * ((n - 1 : ℝ) * e) := by
    rw [hbr]; field_simp
  rcases lt_or_ge br 0 with hneg | hbr0
  · -- the unconstrained best reply is negative: then only `e = 0` could be a best reply,
    -- and `e = 0` makes it `K/(2b) > 0`
    exfalso
    have hX : K - b * ((n - 1 : ℝ) * e) < 0 := by
      rw [← hbr2]; exact mul_neg_of_neg_of_pos hneg (by positivity)
    have h0 := hnash 0 le_rfl
    unfold linPayoff at h0
    have hee : b * e ^ 2 ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos he0 hX.le]
    have he : e = 0 := by
      have : e ^ 2 ≤ 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_pos hb hc]
      nlinarith [sq_nonneg e]
    rw [he] at hX
    linarith
  have h := hnash br hbr0
  unfold linPayoff at h
  -- payoff(br) - payoff(e) = b (e - br)^2
  have hkey : (br * (K - b * (br + (n - 1 : ℝ) * e))) - (e * (K - b * (e + (n - 1 : ℝ) * e)))
      = b * (e - br) ^ 2 := by
    rw [hbr]; field_simp; ring
  have hsq : b * (e - br) ^ 2 ≤ 0 := by linarith
  have h0 : (e - br) ^ 2 = 0 := by
    have := sq_nonneg (e - br)
    have : (e - br) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hb hc
      linarith
    linarith
  have heq : e = br := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0]
  have h2 : br * (2 * b) = K - b * ((n - 1 : ℝ) * e) := by
    rw [hbr]; field_simp
  have h3 : e * (2 * b) = K - b * ((n - 1 : ℝ) * e) := by
    rw [← h2, ← heq]
  rw [eq_div_iff (by positivity)]
  linear_combination h3

/-- DEFINITION (immediate from `linRent`). Rent is zero at total effort `K/b`. -/
theorem open_access_zero_rent (hb : 0 < b) : linRent K b (K / b) = 0 := by
  unfold linRent; field_simp; ring

/-- **Social optimum.** With `b > 0`, total effort `K/(2b)`, half the open-access level, maximises
rent, and uniquely so. -/
theorem linear_optimum (hb : 0 < b) (E : ℝ) :
    linRent K b E ≤ linRent K b (K / (2 * b)) ∧
      (linRent K b E = linRent K b (K / (2 * b)) → E = K / (2 * b)) ∧
      K / (2 * b) = (1 / 2) * (K / b) := by
  have hkey : linRent K b (K / (2 * b)) - linRent K b E = b * (E - K / (2 * b)) ^ 2 := by
    unfold linRent; field_simp; ring
  refine ⟨by nlinarith [mul_nonneg hb.le (sq_nonneg (E - K / (2 * b)))], fun h => ?_,
    by field_simp⟩
  have : b * (E - K / (2 * b)) ^ 2 = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left hb.ne'
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
  linarith

/-- **Nash total is `n/(n+1)` of open access.** -/
theorem linear_nash_total (hb : 0 < b) (n : ℕ) :
    n * (K / ((n + 1) * b)) = (n / (n + 1)) * (K / b) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  field_simp

/-- **Overuse.** With `K > 0`, `b > 0`: Nash total exceeds the optimum iff `n ≥ 2`. -/
theorem linear_overuse (hK : 0 < K) (hb : 0 < b) (n : ℕ) :
    K / (2 * b) < n * (K / ((n + 1) * b)) ↔ 2 ≤ n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have : (1 : ℝ) < n := by nlinarith [mul_pos hK hb]
    exact_mod_cast this
  · intro h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith [mul_pos hK hb]

/-- **Rent at the Nash equilibrium** is `4n/(n+1)²` of the maximal rent. -/
theorem linear_rent_ratio (hK : K ≠ 0) (hb : 0 < b) (n : ℕ) :
    linRent K b (n * (K / ((n + 1) * b))) = (4 * n / (n + 1) ^ 2) * linRent K b (K / (2 * b)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold linRent
  field_simp
  ring

/-- **Rent dissipation.** Rent at the Nash equilibrium tends to `0` as `n → ∞`. -/
theorem rent_dissipation (hb : 0 < b) :
    Tendsto (fun n : ℕ => linRent K b (n * (K / ((n + 1) * b)))) atTop (𝓝 0) := by
  have hform : ∀ n : ℕ, linRent K b (n * (K / ((n + 1) * b))) =
      (K ^ 2 / b) * ((n / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1))) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    unfold linRent; field_simp; ring
  simp_rw [hform]
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h.const_mul (K ^ 2 / b)

/-- **Nash total effort tends to the open-access level** as `n → ∞`. -/
theorem nash_total_tendsto_open_access (hb : 0 < b) :
    Tendsto (fun n : ℕ => n * (K / ((n + 1) * b))) atTop (𝓝 (K / b)) := by
  simp_rw [linear_nash_total hb]
  simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (K / b)

/-- ILLUSTRATION. In the linear model (`a > c`, `b > 0`, `n ≥ 2`), `K/(2b) < n·K/((n+1)b)`,
proved by applying `nash_total_exceeds_optimum` (its hypotheses are discharged in the proof;
the statement itself is the inequality, as in `linear_overuse`). -/
theorem linear_witness {a c : ℝ} (hac : c < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    (a - c) / (2 * b) < n * ((a - c) / ((n + 1) * b)) := by
  have hn' : (0 : ℝ) < n + 1 := by positivity
  apply nash_total_exceeds_optimum (A := fun E => a - b * E) (A' := fun _ => -b) (c := c)
  · intro E
    exact ((hasDerivAt_id' E).const_mul b).const_sub a |>.congr_deriv (by ring)
  · intro x y hxy
    show a - b * y + y * -b ≤ a - b * x + x * -b
    nlinarith
  · exact hn
  · exact div_pos (by linarith) (by positivity)
  · show -b < 0; linarith
  · intro x hx
    rw [(linPayoff_eq a b c x _).1, (linPayoff_eq a b c _ _).1]
    exact (linear_nash (sub_pos.2 hac) hb n).2 x hx
  · intro E
    rw [(linPayoff_eq a b c E 0).2, (linPayoff_eq a b c _ 0).2]
    exact (linear_optimum hb E).1

end Linear

end

end Unification.Anthro.Commons


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
