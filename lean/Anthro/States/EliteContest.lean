/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Games.Contest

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

/-- An aspirant's payoff from spending `x` when the others spend `S` in total.
Alias of `Games.Contest.tullockPayoff` in the upstream package `whole`. -/
abbrev payoff (V x S : ℝ) : ℝ := Games.Contest.tullockPayoff V x S

/-- Symmetric equilibrium effort `(n-1)V/n²`.
Alias of `Games.Contest.tullockNashEffort` in the upstream package `whole`. -/
abbrev nashEffort (V : ℝ) (n : ℕ) : ℝ := Games.Contest.tullockNashEffort V n

/-- **Symmetric Nash equilibrium.** With `n ≥ 2`, `V > 0`, no aspirant gains by any spending
`x ≥ 0` when the others spend `x*` each.
Proof: the general lemma `Games.Contest.tullock_nash` in the upstream package `whole`. -/
theorem tullock_nash {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    payoff V x ((n - 1 : ℝ) * nashEffort V n) ≤
      payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) :=
  Games.Contest.tullock_nash hV hn hx

/-- **Uniqueness.** With `n ≥ 2`, `V > 0`: if `e ≥ 0` each is a symmetric Nash equilibrium (no
aspirant gains by any `x ≥ 0`), then `e = (n-1)V/n²`.
Proof: the general lemma `Games.Contest.tullock_nash_unique` in the upstream package `whole`. -/
theorem nash_unique {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {e : ℝ} (he : 0 ≤ e)
    (hnash : ∀ x, 0 ≤ x → payoff V x ((n - 1 : ℝ) * e) ≤ payoff V e ((n - 1 : ℝ) * e)) :
    e = nashEffort V n :=
  Games.Contest.tullock_nash_unique hV hn he hnash

/-- BRIDGE. **Each aspirant's payoff at the symmetric equilibrium is `V/n²`.**
Proof: the general lemma `Games.Contest.tullock_nash_payoff` in the upstream package `whole`. -/
theorem nash_rent (V : ℝ) {n : ℕ} (hn : 2 ≤ n) (hV : 0 < V) :
    payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) = V / n ^ 2 :=
  Games.Contest.tullock_nash_payoff V hn hV

/-- DEFINITION (arithmetic of `nashEffort`; the Nash property is not used).
`n · nashEffort V n = (n-1)/n · V`.
Proof: the general lemma `Games.Contest.tullock_total_effort` in the upstream package `whole`. -/
theorem total_expenditure (V : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    n * nashEffort V n = (n - 1) / n * V :=
  Games.Contest.tullock_total_effort V hn

/-- DEFINITION (arithmetic). For `V > 0`, `(n-1)/n · V` is strictly increasing in `n ≥ 1`.
Proof: the general lemma `Games.Contest.tullock_total_effort_strictMono` in the upstream package `whole`. -/
theorem total_expenditure_strictMono {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ((n : ℝ) - 1) / n * V < ((m : ℝ) - 1) / m * V :=
  Games.Contest.tullock_total_effort_strictMono hV hn hnm

/-- DEFINITION (arithmetic). `(n-1)/n · V` tends to `V` as `n → ∞`.
Proof: the general lemma `Games.Contest.tullock_total_effort_tendsto` in the upstream package `whole`. -/
theorem total_expenditure_tendsto (V : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n * V) atTop (𝓝 V) :=
  Games.Contest.tullock_total_effort_tendsto V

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
