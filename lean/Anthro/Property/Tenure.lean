/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Commons.Tragedy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Land tenure, investment, and when property rights emerge

H. Demsetz (1967), "Toward a theory of property rights", *American Economic Review*
57(2):347–359 [verify DOI]. Stylised models, not Demsetz's.

## Insecure tenure

A cultivator can make an improvement (terraces, trees, drains) costing `I` that returns `R`,
but loses the return with probability `p` (expropriation by a stronger person, eviction, a
disputed claim).

* `invests_iff`: the improvement pays iff `(1-p)·R > I`, i.e. iff `p < 1 - I/R` (`R > 0`).
* `titling_preserves`: lowering `p` (titling, a recognised claim) never turns investment off.
* Continuous investment `x ≥ 0` with return `a·√x`: `optimal_investment` gives the unique
  optimum `x* = ((1-p)·a/2)²`, and `investment_strictAnti`: it strictly rises as `p` falls.

## When rights emerge

`n` persons share access to a resource with the linear yield of `Anthro/Commons/Tragedy.lean`
(average product `K - b·E` net of cost). Under open access they reach the Nash total effort of
that file; a single holder with exclusive rights would choose the rent-maximising effort. The
internalisation gain is the difference in rent; enforcing exclusive rights costs `F`.

* `internalisation_gain_eq`: the gain is exactly `(K²/(4b))·((n-1)/(n+1))²`.
* `sole_user_no_gain`: with one user there is nothing to internalise.
* `gain_mono`: the gain rises with the number of users.
* `rights_emerge_iff`: rights pay iff `F` is below the gain (the Demsetz condition, an
  unfolding), and `rights_eventually_iff`: rights pay for every large enough number of users
  iff `F < K²/(4b)`, the whole optimal rent.

NAMED PREMISES: the cultivator is risk-neutral (expected return is what counts); in the
emergence model the users share the gain and the enforcement cost, so comparing totals is
comparing each user's share.

Readings (that titling programmes raise investment where expropriation risk was the binding
constraint, and that rights appear where rising value or rising numbers of users make the gain
exceed enforcement costs) are THESIS.
-/

namespace Unification.Anthro.Property.Tenure

open Filter Topology Unification.Anthro.Commons

noncomputable section

/-! ## Insecure tenure -/

/-- The improvement pays: expected return exceeds cost. -/
def Invests (p R I : ℝ) : Prop := I < (1 - p) * R

/-- **Exact threshold.** -/
theorem invests_iff {p R I : ℝ} (hR : 0 < R) : Invests p R I ↔ p < 1 - I / R := by
  unfold Invests
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hR]

/-- **Titling preserves investment**: lowering `p` never turns it off (`R ≥ 0`). -/
theorem titling_preserves {p p' R I : ℝ} (hR : 0 ≤ R) (hp : p' ≤ p) (h : Invests p R I) :
    Invests p' R I := by
  unfold Invests at *
  nlinarith

/-- Payoff of investing `x ≥ 0` with return `a·√x`, kept with probability `1 - p`. -/
def invPayoff (p a x : ℝ) : ℝ := (1 - p) * a * Real.sqrt x - x

/-- The optimal investment. -/
def optInv (p a : ℝ) : ℝ := ((1 - p) * a / 2) ^ 2

/-- **Optimal investment under insecure tenure** (`p ≤ 1`, `a ≥ 0`): `optInv` maximises the payoff
over `x ≥ 0`, uniquely. -/
theorem optimal_investment {p a : ℝ} (hp : p ≤ 1) (ha : 0 ≤ a) :
    (∀ x, 0 ≤ x → invPayoff p a x ≤ invPayoff p a (optInv p a)) ∧
      (∀ x, 0 ≤ x → invPayoff p a x = invPayoff p a (optInv p a) → x = optInv p a) := by
  have hm : 0 ≤ (1 - p) * a / 2 := by
    apply div_nonneg (mul_nonneg (by linarith) ha) (by norm_num)
  have hopt : invPayoff p a (optInv p a) = ((1 - p) * a / 2) ^ 2 := by
    unfold invPayoff optInv
    rw [Real.sqrt_sq hm]; ring
  have hform : ∀ x, 0 ≤ x → invPayoff p a x =
      ((1 - p) * a / 2) ^ 2 - (Real.sqrt x - (1 - p) * a / 2) ^ 2 := by
    intro x hx
    unfold invPayoff
    have := Real.sq_sqrt hx
    nlinarith [this]
  refine ⟨fun x hx => ?_, fun x hx heq => ?_⟩
  · rw [hform x hx, hopt]; nlinarith [sq_nonneg (Real.sqrt x - (1 - p) * a / 2)]
  · rw [hform x hx, hopt] at heq
    have h0 : (Real.sqrt x - (1 - p) * a / 2) ^ 2 = 0 := by linarith
    have : Real.sqrt x = (1 - p) * a / 2 := by nlinarith [sq_eq_zero_iff.1 h0]
    unfold optInv
    rw [← this, Real.sq_sqrt hx]

/-- **Titling raises investment**: for `a > 0` the optimum strictly rises as `p` falls on
`p ≤ 1`. -/
theorem investment_strictAnti {a : ℝ} (ha : 0 < a) {p p' : ℝ} (hp : p' < p) (hp1 : p ≤ 1) :
    optInv p a < optInv p' a := by
  unfold optInv
  have h1 : 0 ≤ (1 - p) * a / 2 := div_nonneg (mul_nonneg (by linarith) ha.le) (by norm_num)
  have h2 : (1 - p) * a / 2 < (1 - p') * a / 2 := by nlinarith
  exact pow_lt_pow_left₀ h2 h1 (by norm_num)

/-! ## When rights emerge -/

/-- Rent gained by moving from open access with `n` users to the rent-maximising effort. -/
def gain (K b : ℝ) (n : ℕ) : ℝ :=
  linRent K b (K / (2 * b)) - linRent K b (n * (K / ((n + 1) * b)))

/-- **The internalisation gain.** -/
theorem internalisation_gain_eq {K b : ℝ} (hb : 0 < b) (n : ℕ) :
    gain K b n = K ^ 2 / (4 * b) * (((n : ℝ) - 1) / (n + 1)) ^ 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold gain linRent
  field_simp
  ring

theorem sole_user_no_gain {K b : ℝ} (hb : 0 < b) : gain K b 1 = 0 := by
  rw [internalisation_gain_eq hb]; norm_num

/-- **The gain rises with the number of users** (`n ≥ 1`). -/
theorem gain_mono {K b : ℝ} (hb : 0 < b) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    gain K b n ≤ gain K b m := by
  rw [internalisation_gain_eq hb, internalisation_gain_eq hb]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : 0 ≤ ((n : ℝ) - 1) / (n + 1) := div_nonneg (by linarith) (by linarith)
  apply pow_le_pow_left₀ h0
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Rights pay: the internalisation gain exceeds the enforcement cost. -/
def RightsPay (K b F : ℝ) (n : ℕ) : Prop := F < gain K b n

/-- **The Demsetz condition, exactly.** -/
theorem rights_emerge_iff {K b F : ℝ} (hb : 0 < b) (n : ℕ) :
    RightsPay K b F n ↔ F < K ^ 2 / (4 * b) * (((n : ℝ) - 1) / (n + 1)) ^ 2 := by
  rw [RightsPay, internalisation_gain_eq hb]

/-- **Rights pay for all large enough numbers of users iff `F` is below the whole optimal
rent.** -/
theorem rights_eventually_iff {K b F : ℝ} (hb : 0 < b) :
    (∃ N : ℕ, ∀ n, N ≤ n → RightsPay K b F n) ↔ F < K ^ 2 / (4 * b) := by
  have hR : 0 ≤ K ^ 2 / (4 * b) := by positivity
  constructor
  · rintro ⟨N, hN⟩
    have h := hN N le_rfl
    set n := N
    rw [rights_emerge_iff hb] at h
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hle : (((n : ℝ) - 1) / (n + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  · intro h
    have hlim : Tendsto (fun n : ℕ => K ^ 2 / (4 * b) * (((n : ℝ) - 1) / (n + 1)) ^ 2) atTop
        (𝓝 (K ^ 2 / (4 * b) * (1 - 2 * 0) ^ 2)) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 : Tendsto (fun n : ℕ => (1 - 2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (1 - 2 * 0)) :=
        (h0.const_mul 2).const_sub 1
      have h2 := (h1.pow 2).const_mul (K ^ 2 / (4 * b))
      refine h2.congr fun n => ?_
      have hn : (0 : ℝ) < n + 1 := by positivity
      congr 2
      field_simp
      ring
    simp only [mul_zero, sub_zero, one_pow, mul_one] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds h))
    exact ⟨N, fun n hn => (rights_emerge_iff hb n).2 (hN n hn)⟩

end

end Unification.Anthro.Property.Tenure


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
