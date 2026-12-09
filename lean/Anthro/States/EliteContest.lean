/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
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
* `total_expenditure`: total expenditure is exactly `(n-1)/n · V`.
* `total_expenditure_strictMono`: it rises strictly with `n`; `total_expenditure_tendsto`: it
  tends to the whole prize.
* `waste_per_position`: expenditure per position is `(n-1)/n · v`; when aspirants outgrow a fixed
  number of positions, the effort spent per position rises.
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

/-- **Total expenditure is `(n-1)/n` of the prize.** -/
theorem total_expenditure (V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * nashEffort V n = (n - 1) / n * V := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold nashEffort; field_simp

/-- **More aspirants, more expenditure.** For `V > 0`, `(n-1)/n · V` is strictly increasing in
`n ≥ 1`. -/
theorem total_expenditure_strictMono {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ((n : ℝ) - 1) / n * V < ((m : ℝ) - 1) / m * V := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := by linarith
  apply mul_lt_mul_of_pos_right _ hV
  rw [div_lt_div_iff₀ (by linarith) hm0]
  nlinarith

/-- **Full dissipation in the limit.** Total expenditure tends to the whole prize as `n → ∞`. -/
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

/-- **Waste per position.** With `K ≥ 1` positions of value `v` (`V = K·v`), expenditure per
position is `(n-1)/n · v`, and for `v > 0` it rises strictly as aspirants increase. -/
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
