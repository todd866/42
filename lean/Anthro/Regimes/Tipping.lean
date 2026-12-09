/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Protest thresholds, tipping and preference falsification

M. Granovetter (1978), "Threshold models of collective behavior", *American Journal of Sociology*
83(6):1420–1443, doi 10.1086/226707; T. Kuran (1991), "Now out of never: the element of surprise
in the East European revolution of 1989", *World Politics* 44(1):7–48, doi 10.2307/2010422.

## Setting

`n` persons, numbered `0, …, n-1`. Person `i` has a threshold `t i`: she joins the protest once at
least `t i` persons are already in. Given `r` participants, the number who want to be in is
`joiners n t r` (the unnormalised threshold distribution function at `r`). Starting from nobody,
everyone updates together: `r₀ = 0`, `r_{k+1} = joiners r_k`. The equilibrium is `r_{n+1}`.

## Results

* `equilibrium_isLeast`: the equilibrium is the least fixed point of `joiners` (Granovetter's first
  crossing of the distribution function with the diagonal), and the process is constant from step
  `n + 1` on (`iterate_stable`).
* `granovetter_example`: thresholds `0, 1, 2, …, n-1` give equilibrium `n` (everyone protests).
  Raising the threshold of person `1` from `1` to `2`, and changing nothing else, gives
  equilibrium `1`: participation falls from `n/n = 1` to `1/n`. `granovetter_hundred` is his
  `n = 100` case.
* **Preference falsification (Kuran).** A person privately opposes the regime iff her threshold is
  at most the population size (`t i ≤ n`), i.e. she would join at full participation;
  `privateOpposition` counts them. `public_le_private`: public
  participation never exceeds private opposition. `falsification_example`: in both distributions
  above all `n` persons privately oppose; publicly the gap is `0` in one and `n - 1` in the other.
  The cascade in the first distribution reveals every private opponent.
-/

namespace Unification.Anthro.Regimes.Tipping

open Finset

variable (n : ℕ) (t : ℕ → ℕ)

/-- Number of persons whose threshold is met when `r` are already in. -/
def joiners (r : ℕ) : ℕ := ((range n).filter (fun i => t i ≤ r)).card

/-- Equilibrium participation: the simultaneous-update process from nobody, run `n + 1` steps. -/
def equilibrium : ℕ := (joiners n t)^[n + 1] 0

/-- Persons who privately oppose: those whose threshold is at most the population size `n`
(they would join at full participation). -/
def privateOpposition : ℕ := joiners n t n

variable {n t}

theorem joiners_mono {r r' : ℕ} (h : r ≤ r') : joiners n t r ≤ joiners n t r' := by
  unfold joiners
  refine card_le_card fun i hi => ?_
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

theorem joiners_le (r : ℕ) : joiners n t r ≤ n := by
  unfold joiners
  exact (card_filter_le _ _).trans (card_range n).le

theorem iterate_mono (k : ℕ) : (joiners n t)^[k] 0 ≤ (joiners n t)^[k + 1] 0 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
    exact joiners_mono ih

theorem iterate_le_fixed {r : ℕ} (hr : joiners n t r = r) (k : ℕ) :
    (joiners n t)^[k] 0 ≤ r := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hr]
    exact joiners_mono ih

theorem iterate_fixed_or_ge (k : ℕ) :
    joiners n t ((joiners n t)^[k] 0) = (joiners n t)^[k] 0 ∨ k ≤ (joiners n t)^[k] 0 := by
  induction k with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    have hm := iterate_mono (n := n) (t := t) k
    rw [Function.iterate_succ_apply'] at hm ⊢
    rcases ih with h | h
    · left; rw [h, h]
    · by_cases he : joiners n t ((joiners n t)^[k] 0) = (joiners n t)^[k] 0
      · left; rw [he, he]
      · right; omega

theorem equilibrium_fixed : joiners n t (equilibrium n t) = equilibrium n t := by
  rcases iterate_fixed_or_ge (n := n) (t := t) (n + 1) with h | h
  · exact h
  · have : (joiners n t)^[n + 1] 0 ≤ n := by
      rw [Function.iterate_succ_apply']; exact joiners_le _
    unfold equilibrium; omega

/-- **The equilibrium is the least fixed point of the threshold distribution function.** -/
theorem equilibrium_isLeast : IsLeast {r | joiners n t r = r} (equilibrium n t) :=
  ⟨equilibrium_fixed, fun _ hr => iterate_le_fixed hr _⟩

/-- The process stays at the equilibrium from step `n + 1` on. -/
theorem iterate_stable (k : ℕ) : (joiners n t)^[n + 1 + k] 0 = equilibrium n t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih, equilibrium_fixed]

/-- **Public participation never exceeds private opposition.** -/
theorem public_le_private : equilibrium n t ≤ privateOpposition n t := by
  rw [← equilibrium_fixed]
  exact joiners_mono (by rw [← equilibrium_fixed]; exact joiners_le _)

/-! ## Granovetter's example -/

/-- Thresholds `0, 1, 2, …`: person `i` needs `i` others. -/
def uniformThresholds : ℕ → ℕ := fun i => i

/-- The same, except person `1` needs `2`. -/
def perturbedThresholds : ℕ → ℕ := fun i => if i = 1 then 2 else i

theorem perturbed_one_change :
    perturbedThresholds 1 = uniformThresholds 1 + 1 ∧
      ∀ i, i ≠ 1 → perturbedThresholds i = uniformThresholds i := by
  refine ⟨rfl, fun i hi => ?_⟩
  simp [perturbedThresholds, uniformThresholds, hi]

theorem equilibrium_uniform : equilibrium n uniformThresholds = n := by
  have hfix : joiners n uniformThresholds n = n := by
    unfold joiners uniformThresholds
    rw [filter_true_of_mem (fun i hi => (mem_range.1 hi).le), card_range]
  apply le_antisymm (equilibrium_isLeast.2 hfix)
  by_contra hlt
  push Not at hlt
  have h := (equilibrium_fixed (n := n) (t := uniformThresholds))
  set e := equilibrium n uniformThresholds
  have : joiners n uniformThresholds e = e + 1 := by
    unfold joiners uniformThresholds
    have : (range n).filter (fun i => i ≤ e) = range (e + 1) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  omega

theorem equilibrium_perturbed (hn : 1 ≤ n) : equilibrium n perturbedThresholds = 1 := by
  have hset : ∀ r, r ≤ 1 → (range n).filter (fun i => perturbedThresholds i ≤ r) = {0} := by
    intro r hr
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; unfold perturbedThresholds at h; split_ifs at h <;> omega
    · rintro rfl; unfold perturbedThresholds; simp; omega
  have hfix : joiners n perturbedThresholds 1 = 1 := by
    unfold joiners; rw [hset 1 le_rfl, card_singleton]
  have h0 : joiners n perturbedThresholds 0 = 1 := by
    unfold joiners; rw [hset 0 (Nat.zero_le _), card_singleton]
  have hle := equilibrium_isLeast.2 hfix
  have hf := equilibrium_fixed (n := n) (t := perturbedThresholds)
  interval_cases h : equilibrium n perturbedThresholds
  · rw [h0] at hf; exact absurd hf one_ne_zero
  · rfl

/-- **Granovetter's example.** For `n ≥ 1` persons, thresholds `0, 1, …, n-1` give equilibrium
participation `n`; changing only person `1`'s threshold from `1` to `2` gives `1`. -/
theorem granovetter_example (hn : 1 ≤ n) :
    equilibrium n uniformThresholds = n ∧ equilibrium n perturbedThresholds = 1 :=
  ⟨equilibrium_uniform, equilibrium_perturbed hn⟩

/-- Granovetter's hundred-person case: participation share `1` versus `1/100`. -/
theorem granovetter_hundred :
    (equilibrium 100 uniformThresholds : ℝ) / 100 = 1 ∧
      (equilibrium 100 perturbedThresholds : ℝ) / 100 = 1 / 100 := by
  rw [equilibrium_uniform, equilibrium_perturbed (by norm_num)]
  norm_num

/-- **Preference falsification example.** For `n ≥ 2`, all `n` persons privately oppose under both
distributions; public participation is `n` under one and `1` under the other. -/
theorem falsification_example (hn : 2 ≤ n) :
    privateOpposition n uniformThresholds = n ∧ privateOpposition n perturbedThresholds = n ∧
      privateOpposition n uniformThresholds - equilibrium n uniformThresholds = 0 ∧
      privateOpposition n perturbedThresholds - equilibrium n perturbedThresholds = n - 1 := by
  have hu : privateOpposition n uniformThresholds = n := by
    unfold privateOpposition joiners uniformThresholds
    rw [filter_true_of_mem (fun i hi => (mem_range.1 hi).le), card_range]
  have hp : privateOpposition n perturbedThresholds = n := by
    unfold privateOpposition joiners
    rw [filter_true_of_mem, card_range]
    intro i hi
    have := mem_range.1 hi
    unfold perturbedThresholds; split_ifs <;> omega
  refine ⟨hu, hp, ?_, ?_⟩
  · rw [hu, equilibrium_uniform]; simp
  · rw [hp, equilibrium_perturbed (by omega)]

end Unification.Anthro.Regimes.Tipping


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
