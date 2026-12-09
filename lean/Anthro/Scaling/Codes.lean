/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Scaling.FlatBound

/-!
# Codes substitute for ties

A group of `N` persons. Some of them, the set `H`, carry a shared code (a marker, a rank, a
title) at a fixed cost `κ` per period. Two code-holders can cooperate without a tie. Every other
pair needs a tie, at `τ` per period to each of its two members. Each person has time `T`.

So a code-holder pays `κ` plus `τ` for each person outside `H`; a person outside `H` pays `τ`
for each of the other `N - 1` (`load`).

## Main results (labels as in `docs/SCALING.md`)

* `all_code_feasible_iff` (ILLUSTRATION): when everyone carries the code, the group is within budget iff
  `κ ≤ T`, for every `N`. Group size is then not bounded by the time budget at all.
* `code_unbounded` (ILLUSTRATION): if `κ ≤ T`, there are groups within budget of every size.
* `code_cheaper_iff` (ILLUSTRATION): per person, the universal code costs less than the flat
  group's ties iff `κ < τ·(N - 1)`.
* `code_unbounded_of_lt` (PROVED): in particular, `κ < τ·⌊T/τ⌋` (the code costs less than the ties of a
  largest flat group) already gives groups within budget of every size; `κ ≤ T` is the sharp
  condition.
* `beyond_flat_iff` (PROVED): above the flat bound (`N > ⌊T/τ⌋ + 1`) a group is within budget iff
  everyone carries the code and `κ ≤ T`. A partial code does not help: one person without it
  must tie to all `N - 1` others.
* `beyond_flat_code_cheaper` (PROVED): above the flat bound, a feasible code is always cheaper per person
## Main results (PROVED)

* `all_code_feasible_iff`: when everyone carries the code, the group is within budget iff
  `κ ≤ T`, for every `N`. Group size is then not bounded by the time budget at all.
* `code_unbounded`: if `κ ≤ T`, there are groups within budget of every size.
* `code_cheaper_iff`: per person, the universal code costs less than the flat group's ties iff
  `κ < τ·(N - 1)`: the code pays for itself once the group exceeds `κ/τ + 1`.
* `code_unbounded_of_lt`: in particular, `κ < τ·⌊T/τ⌋` (the code costs less than the ties of a
  largest flat group) already gives groups within budget of every size; `κ ≤ T` is the sharp
  condition.
* `beyond_flat_iff`: above the flat bound (`N > ⌊T/τ⌋ + 1`) a group is within budget iff
  everyone carries the code and `κ ≤ T`. A partial code does not help: one person without it
  must tie to all `N - 1` others.
* `beyond_flat_code_cheaper`: above the flat bound, a feasible code is always cheaper per person
  than the flat ties.

The code-substitution module of the 42 main tree and the reliable-badge module `Anthro.Badge`
treat the same substitution with role categories and signalling; this module
treats the group-size consequence only.

THESIS (not proved): that shared markers, ranks and titles are how human groups grow past the
size personal ties allow.
-/

namespace Unification.Anthro.Scaling.Codes

open Finset Unification.Anthro.Scaling.FlatBound

variable {N : ℕ}

/-- Time a person spends: code plus ties to everyone outside `H` (holders), or ties to all
`N - 1` others (non-holders). -/
noncomputable def load (τ κ : ℝ) (H : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ H then κ + τ * (Hᶜ.card : ℝ) else τ * ((N : ℝ) - 1)

/-- Everyone is within budget. -/
def Feasible (T τ κ : ℝ) (H : Finset (Fin N)) : Prop := ∀ i, load τ κ H i ≤ T

theorem all_code_feasible_iff {T τ κ : ℝ} (hN : 1 ≤ N) :
    Feasible T τ κ (univ : Finset (Fin N)) ↔ κ ≤ T := by
  constructor
  · intro h
    have := h ⟨0, hN⟩
    simpa [load] using this
  · intro h i
    simpa [load] using h

theorem code_unbounded {T τ κ : ℝ} (h : κ ≤ T) (n : ℕ) :
    ∃ N, n ≤ N ∧ Feasible T τ κ (univ : Finset (Fin N)) :=
  ⟨n + 1, by omega, (all_code_feasible_iff (by omega)).2 h⟩

theorem code_unbounded_of_lt {T τ κ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (h : κ < τ * (⌊T / τ⌋₊ : ℝ)) (n : ℕ) :
    ∃ N, n ≤ N ∧ Feasible T τ κ (univ : Finset (Fin N)) := by
  have hf : (⌊T / τ⌋₊ : ℝ) ≤ T / τ := Nat.floor_le (div_nonneg hT hτ.le)
  have : τ * (⌊T / τ⌋₊ : ℝ) ≤ T := by rw [mul_comm, ← le_div_iff₀ hτ]; exact hf
  exact code_unbounded (by linarith) n

theorem code_cheaper_iff {τ κ : ℝ} (i : Fin N) :
    load τ κ (univ : Finset (Fin N)) i < load τ κ (∅ : Finset (Fin N)) i ↔
      κ < τ * ((N : ℝ) - 1) := by
  simp [load]

/-- With nobody carrying the code, feasibility is the flat bound. -/
theorem no_code_iff_flat {T τ κ : ℝ} (hN : 1 ≤ N) :
    Feasible T τ κ (∅ : Finset (Fin N)) ↔ FlatFeasible T τ N := by
  constructor
  · intro h
    have := h ⟨0, hN⟩
    simp only [load, notMem_empty, ite_false] at this
    unfold FlatFeasible; linarith
  · intro h i
    simp only [load, notMem_empty, ite_false]
    unfold FlatFeasible at h; linarith

/-- **Above the flat bound, only a universal code works.** -/
theorem beyond_flat_iff {T τ κ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hN : ⌊T / τ⌋₊ + 1 < N)
    (H : Finset (Fin N)) : Feasible T τ κ H ↔ H = univ ∧ κ ≤ T := by
  have hN1 : 1 ≤ N := by omega
  have hflat : ¬ FlatFeasible T τ N := fun h => by
    have := (flat_feasible_iff hT hτ hN1).1 h; omega
  constructor
  · intro h
    have hH : H = univ := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, i ∉ H := by
        by_contra hall; push Not at hall
        exact hne (eq_univ_of_forall hall)
      have := h i
      simp only [load, hi, ↓reduceIte] at this
      exact hflat (by unfold FlatFeasible; linarith)
    subst hH
    exact ⟨rfl, (all_code_feasible_iff hN1).1 h⟩
  · rintro ⟨rfl, hκ⟩
    exact (all_code_feasible_iff hN1).2 hκ

/-- **Above the flat bound, a feasible code is cheaper than ties.** -/
theorem beyond_flat_code_cheaper {T τ κ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hN : ⌊T / τ⌋₊ + 1 < N)
    (hκ : κ ≤ T) : κ < τ * ((N : ℝ) - 1) := by
  have hN1 : 1 ≤ N := by omega
  have : ¬ FlatFeasible T τ N := fun h => by
    have := (flat_feasible_iff hT hτ hN1).1 h; omega
  unfold FlatFeasible at this
  push Not at this
  linarith

end Unification.Anthro.Scaling.Codes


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
