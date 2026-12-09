/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Coups as coordination, and the price of coup-proofing

J. T. Quinlivan (1999), "Coup-proofing: its practice and consequences in the Middle East",
*International Security* 24(2):131–165, doi 10.1162/016228899560202; F. W. Lanchester (1916),
*Aircraft in Warfare: The Dawn of the Fourth Arm*, Constable (no DOI). Stylised; the
square-law dynamics are in `Anthro.Power.Lanchester`.

## Setting

A leader's armed officers number `N`. Some of them (the conspirators) join a coup; the rest
defend the leader.

* **One force** (`UnifiedSucceeds`): the coup succeeds iff the conspirators are a strict majority,
  `N < 2·j`.
* **`m` counterbalancing forces of `s` officers each** (`SplitSucceeds`): NAMED PREMISE (veto of
  each force) a force not captured defends the leader on its own, so the coup succeeds iff the
  conspirators are a strict majority in **every** force.
* **Fighting effectiveness**: under Lanchester's square law a force of `k` fighters of
  effectiveness `e` has fighting strength `e·k²`. NAMED PREMISE (piecemeal): counterbalanced
  forces, built not to coordinate with one another, fight an armed opponent as separate forces,
  so their strength is `e·Σ kᵢ²` (`squareStrength`).

## Results

* `unified_threshold`: one force of `N ≥ 1` needs exactly `⌊N/2⌋ + 1` conspirators.
* `split_threshold`: `m` forces of `s ≥ 1` need exactly `m·(⌊s/2⌋ + 1)`.
* `coup_proofing_tradeoff`: for even `s` and `m ≥ 1` (total `N = m·s`), splitting raises the
  least number of conspirators by exactly `m - 1`, and divides square-law strength by exactly `m`.
* `piecemeal_le_concentrated`: any split has square-law strength at most that of the whole force.
-/

namespace Unification.Anthro.Regimes.Coups

open Finset

/-- A coup with `j` conspirators in one force of `N` succeeds. -/
def UnifiedSucceeds (N j : ℕ) : Prop := j ≤ N ∧ N < 2 * j

/-- A coup with `j i` conspirators in force `i` (each of `s` officers) succeeds. -/
def SplitSucceeds (m s : ℕ) (j : Fin m → ℕ) : Prop := ∀ i, j i ≤ s ∧ s < 2 * j i

/-- Square-law fighting strength of forces of sizes `k i`, fighting separately. -/
def squareStrength {m : ℕ} (e : ℝ) (k : Fin m → ℕ) : ℝ := e * ∑ i, ((k i : ℝ)) ^ 2

/-- **One force: exact coordination threshold** `⌊N/2⌋ + 1` (for `N ≥ 1`). -/
theorem unified_threshold {N : ℕ} (hN : 1 ≤ N) :
    IsLeast {j | UnifiedSucceeds N j} (N / 2 + 1) :=
  ⟨⟨by omega, by omega⟩, fun j ⟨_, h⟩ => by omega⟩

/-- **`m` counterbalancing forces: exact coordination threshold** `m·(⌊s/2⌋ + 1)` (for `s ≥ 1`). -/
theorem split_threshold {m s : ℕ} (hs : 1 ≤ s) :
    IsLeast {c | ∃ j, SplitSucceeds m s j ∧ c = ∑ i, j i} (m * (s / 2 + 1)) := by
  refine ⟨⟨fun _ => s / 2 + 1, fun _ => show s / 2 + 1 ≤ s ∧ s < 2 * (s / 2 + 1) from ⟨by omega, by omega⟩, by simp⟩, ?_⟩
  rintro c ⟨j, hj, rfl⟩
  have : ∑ _i : Fin m, (s / 2 + 1) ≤ ∑ i, j i :=
    sum_le_sum fun i _ => by have := (hj i).2; omega
  simpa using this

/-- **Splitting never adds square-law strength.** -/
theorem piecemeal_le_concentrated {m : ℕ} {e : ℝ} (he : 0 ≤ e) (k : Fin m → ℕ) :
    squareStrength e k ≤ e * ((∑ i, k i : ℕ) : ℝ) ^ 2 := by
  unfold squareStrength
  apply mul_le_mul_of_nonneg_left _ he
  push_cast
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.cast_nonneg _

/-- **The coup-proofing trade-off.** With `m ≥ 1` forces of even size `s ≥ 2` (total `N = m·s`):
the least number of conspirators rises from `N/2 + 1` to `N/2 + 1 + (m - 1)`, and square-law
strength falls from `e·N²` to `e·N²/m`. -/
theorem coup_proofing_tradeoff {m s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) (heven : Even s) (e : ℝ) :
    IsLeast {j | UnifiedSucceeds (m * s) j} ((m * s) / 2 + 1) ∧
    IsLeast {c | ∃ j, SplitSucceeds m s j ∧ c = ∑ i, j i} ((m * s) / 2 + 1 + (m - 1)) ∧
    squareStrength e (fun _ : Fin m => s) * m = e * ((m * s : ℕ) : ℝ) ^ 2 := by
  obtain ⟨a, rfl⟩ := heven
  have h2 : (m * (a + a)) / 2 = m * a := by
    rw [show m * (a + a) = 2 * (m * a) by ring]; omega
  have hsplit : m * ((a + a) / 2 + 1) = (m * (a + a)) / 2 + 1 + (m - 1) := by
    rw [h2, show (a + a) / 2 = a by omega]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  refine ⟨unified_threshold (by nlinarith), ?_, ?_⟩
  · rw [← hsplit]; exact split_threshold (by omega)
  · unfold squareStrength
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

end Unification.Anthro.Regimes.Coups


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
