/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Elite overproduction as a rent-seeking contest

In the style of P. Turchin's elite-overproduction argument (see `Anthro.SocialStructure`), but as
a contest: `n` aspirants (persons) compete for `K` elite positions of value `v` each, total prize
`V = K·v`. Each aspirant spends `x i ≥ 0` (education, patronage, campaigning) and receives the
share `x i / ∑ x` of the positions: a Tullock lottery contest (G. Tullock (1980), "Efficient rent
seeking", in *Toward a Theory of the Rent-Seeking Society*, Texas A&M University Press; reprint
doi 10.1007/978-1-4757-5055-3_2 [verify original pagination]).

## Results

* `tullock_nash`: with `n ≥ 2` and `V > 0`, effort `x* = (n-1)·V/n²` each is a symmetric Nash
  equilibrium (BRIDGE).
* `nash_unique`: it is the only symmetric equilibrium (BRIDGE).
* `total_expenditure`, `total_expenditure_strictMono`, `total_expenditure_tendsto`,
  `waste_per_position` (DEFINITION: arithmetic of `nashEffort`, the Nash property is not used):
  `n · nashEffort = (n-1)/n · V`, which rises strictly with `n` and tends to `V`; per position
  `(n-1)/n · v` (`K` cancels). With `tullock_nash` and `nash_unique` this is total expenditure
  at the symmetric equilibrium.
* `nash_rent`: each aspirant's payoff at the symmetric equilibrium is `V/n²` (BRIDGE).
  Reading (a substitution, not a lemma): with `V = K·v` this is `K·v/n²`, which for fixed `K`
  falls as aspirants multiply, while total waste stays near the whole prize.
-/

namespace Unification.Anthro.States.EliteContest

open Filter Topology

noncomputable section

/-- An aspirant's payoff from spending `x` when the others spend `S` in total. -/
def payoff (V x S : ℝ) : ℝ := V * x / (x + S) - x

/-- Symmetric equilibrium effort `(n-1)V/n²`. -/
def nashEffort (V : ℝ) (n : ℕ) : ℝ := (n - 1) * V / n ^ 2

/-- **Symmetric Nash equilibrium.** With `n ≥ 2`, `V > 0`, no aspirant gains by any spending
`x ≥ 0` when the others spend `x*` each. -/
theorem tullock_nash {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    payoff V x ((n - 1 : ℝ) * nashEffort V n) ≤
      payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hS : 0 < (n - 1 : ℝ) * nashEffort V n := by unfold nashEffort; positivity
  have hy : 0 < x + (n - 1 : ℝ) * nashEffort V n := by linarith
  have hstar : 0 < nashEffort V n + (n - 1 : ℝ) * nashEffort V n := by
    unfold nashEffort; positivity
  have key : payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) -
      payoff V x ((n - 1 : ℝ) * nashEffort V n) =
      (x + (n - 1 : ℝ) * nashEffort V n - (n - 1) * V / n) ^ 2 /
        (x + (n - 1 : ℝ) * nashEffort V n) := by
    unfold payoff
    unfold nashEffort at hy hstar ⊢
    have h1 := hy.ne'
    have h2 := hstar.ne'
    field_simp
    ring
  have : 0 ≤ (x + (n - 1 : ℝ) * nashEffort V n - (n - 1) * V / n) ^ 2 /
      (x + (n - 1 : ℝ) * nashEffort V n) := div_nonneg (sq_nonneg _) hy.le
  linarith

/-- **Uniqueness.** With `n ≥ 2`, `V > 0`: if `e ≥ 0` each is a symmetric Nash equilibrium (no
aspirant gains by any `x ≥ 0`), then `e = (n-1)V/n²`. -/
theorem nash_unique {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e)
    (hnash : ∀ x, 0 ≤ x → payoff V x ((n - 1 : ℝ) * e) ≤ payoff V e ((n - 1 : ℝ) * e)) :
    e = nashEffort V n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases eq_or_lt_of_le he with h0 | hpos
  · -- nobody spends: one aspirant could take everything for `V/2`
    subst h0
    have h := hnash (V / 2) (by positivity)
    unfold payoff at h
    simp only [mul_zero, add_zero, zero_div, sub_zero] at h
    rw [mul_div_assoc, div_self (by positivity : V / 2 ≠ 0)] at h
    linarith
  · set S := (n - 1 : ℝ) * e with hS
    have hSpos : 0 < S := mul_pos (by linarith) hpos
    have hne : e + S ≠ 0 := by linarith
    have hf : HasDerivAt (fun x => payoff V x S) (V * S / (e + S) ^ 2 - 1) e := by
      have h1 := ((hasDerivAt_id' e).const_mul V).div ((hasDerivAt_id' e).add_const S) hne
      have h2 := h1.sub (hasDerivAt_id' e)
      exact h2.congr_deriv (by field_simp; ring)
    have hloc : IsLocalMax (fun x => payoff V x S) e := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      exact hnash x (le_of_lt hx)
    have hfoc := hloc.hasDerivAt_eq_zero hf
    have hkey : V * S = (e + S) ^ 2 := by
      have : V * S / (e + S) ^ 2 = 1 := by linarith
      rw [div_eq_one_iff_eq (pow_ne_zero 2 hne)] at this
      exact this
    have hsum : e + S = n * e := by rw [hS]; ring
    rw [hsum, hS] at hkey
    unfold nashEffort
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (pow_ne_zero 2 hn0)]
    have : e * (n ^ 2 * e) = e * ((n - 1) * V) := by linear_combination -hkey
    have := mul_left_cancel₀ hpos.ne' this
    linarith

/-- BRIDGE. **Each aspirant's payoff at the symmetric equilibrium is `V/n²`.** -/
theorem nash_rent (V : ℝ) {n : ℕ} (hn : 2 ≤ n) (hV : 0 < V) :
    payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) = V / n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hstar : 0 < nashEffort V n + (n - 1 : ℝ) * nashEffort V n := by
    unfold nashEffort; have : (0 : ℝ) < n - 1 := by linarith
    positivity
  unfold payoff
  unfold nashEffort at hstar ⊢
  have := hstar.ne'
  have : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hden : (n - 1 : ℝ) * V / n ^ 2 + (n - 1) * ((n - 1) * V / n ^ 2) = (n - 1) * V / n := by
    field_simp; ring
  rw [hden]
  have hV' : V ≠ 0 := hV.ne'
  field_simp
  ring

/-- DEFINITION (arithmetic of `nashEffort`; the Nash property is not used).
`n · nashEffort V n = (n-1)/n · V`. -/
theorem total_expenditure (V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * nashEffort V n = (n - 1) / n * V := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold nashEffort; field_simp

/-- DEFINITION (arithmetic). For `V > 0`, `(n-1)/n · V` is strictly increasing in `n ≥ 1`. -/
theorem total_expenditure_strictMono {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ((n : ℝ) - 1) / n * V < ((m : ℝ) - 1) / m * V := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := by linarith
  apply mul_lt_mul_of_pos_right _ hV
  rw [div_lt_div_iff₀ (by linarith) hm0]
  nlinarith

/-- DEFINITION (arithmetic). `(n-1)/n · V` tends to `V` as `n → ∞`. -/
theorem total_expenditure_tendsto (V : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n * V) atTop (𝓝 V) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) * V) atTop
      (𝓝 V) := by
    have : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n; push_cast; field_simp
    simp_rw [this]
    simpa using h.mul_const V
  exact (tendsto_add_atTop_iff_nat 1).1 h'

/-- DEFINITION (arithmetic of `nashEffort`). With `K ≥ 1` positions of value `v` (`V = K·v`),
`n · nashEffort (K·v) n / K = (n-1)/n · v`, and for `v > 0`, `(n-1)/n · v` rises strictly with
`n`. -/
theorem waste_per_position {K : ℕ} (hK : 1 ≤ K) (v : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * nashEffort (K * v) n / K = (n - 1) / n * v ∧
      (0 < v → ∀ m, n < m → ((n : ℝ) - 1) / n * v < ((m : ℝ) - 1) / m * v) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨?_, fun hv m hm => total_expenditure_strictMono hv hn hm⟩
  rw [total_expenditure _ hn]
  field_simp

end

end Unification.Anthro.States.EliteContest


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
