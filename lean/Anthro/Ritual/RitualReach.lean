/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Shared ritual as a code that reaches strangers (stylised)

A person has a budget `T > 0` of time and attention. A personal tie costs `τ > 0` to keep and
lets them deal with one person. Learning a group's shared ritual code (its calendar, gestures,
oaths and observances) costs `σ` once and lets them deal with each of the `N` persons who also
know it, without a personal tie to any of them. This restates, for ritual, the tie-versus-code
comparison of `Anthro/Codes/CodeSubstitution.lean` (not imported here).

## Results

* `ties_feasible_iff`: with ties alone, `t` ties fit the budget iff `t ≤ ⌊T/τ⌋`; so reach by
  ties is at most `⌊T/τ⌋` whatever the group size (`ties_reach_le`).
* `code_reach_attained`, `code_reach_le`: with the code (`σ ≤ T`), the best reach is exactly
  `⌊(T-σ)/τ⌋ + N`.
* `code_reach_unbounded`: if the code is affordable (`σ ≤ T`), for every `M` some group size
  and feasible plan with the code reach at least `M` (reach by ties alone is bounded by
  `ties_reach_le`).
* `code_beats_ties`: once `N > ⌊T/τ⌋`, one feasible plan with the code reaches more persons
  than every feasible set of ties.

The Big Gods reading (Norenzayan 2013, *Big Gods: How Religion Transformed Cooperation and
Conflict*, Princeton University Press): that shared rites and moralising beliefs let large
anonymous groups cooperate, is THESIS.
-/

namespace Unification.Anthro.Ritual.RitualReach

noncomputable section

/-- A plan: `t` ties, and whether to learn the code. Its cost. -/
def cost (τ σ : ℝ) (t : ℕ) (code : Bool) : ℝ := t * τ + if code then σ else 0

/-- Its reach in a group of `N` code holders. -/
def reach (N t : ℕ) (code : Bool) : ℕ := t + if code then N else 0

/-- **Ties alone: `t` ties fit iff `t ≤ ⌊T/τ⌋`.** -/
theorem ties_feasible_iff {T τ σ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (t : ℕ) :
    cost τ σ t false ≤ T ↔ t ≤ ⌊T / τ⌋₊ := by
  simp only [cost, Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]

/-- **Reach by ties is bounded by the budget**, whatever the group size. -/
theorem ties_reach_le {T τ σ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) {t : ℕ} (N : ℕ)
    (h : cost τ σ t false ≤ T) : reach N t false ≤ ⌊T / τ⌋₊ := by
  simp only [reach, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact (ties_feasible_iff hτ hT t).1 h

/-- Best reach with the code. -/
def codeReach (T τ σ : ℝ) (N : ℕ) : ℕ := ⌊(T - σ) / τ⌋₊ + N

/-- **The best reach with the code is attained** (`σ ≤ T`). -/
theorem code_reach_attained {T τ σ : ℝ} (hτ : 0 < τ) (hσT : σ ≤ T) (N : ℕ) :
    cost τ σ ⌊(T - σ) / τ⌋₊ true ≤ T ∧ reach N ⌊(T - σ) / τ⌋₊ true = codeReach T τ σ N := by
  refine ⟨?_, by simp [reach, codeReach]⟩
  simp only [cost, ↓reduceIte]
  have h := Nat.floor_le (div_nonneg (sub_nonneg.2 hσT) hτ.le)
  rw [le_div_iff₀ hτ] at h
  linarith

/-- **... and it is the best**: every feasible plan with the code reaches at most `codeReach`. -/
theorem code_reach_le {T τ σ : ℝ} (hτ : 0 < τ) {t : ℕ} (N : ℕ) (h : cost τ σ t true ≤ T) :
    reach N t true ≤ codeReach T τ σ N := by
  simp only [cost, reach, codeReach, ↓reduceIte] at h ⊢
  have ht : (t : ℝ) ≤ (T - σ) / τ := by rw [le_div_iff₀ hτ]; linarith
  have := Nat.le_floor ht
  omega

/-- **Reach through the code is unbounded in the group size**: if the code is affordable, for
every `M` some group size and feasible plan reach at least `M` persons. -/
theorem code_reach_unbounded {T τ σ : ℝ} (hτ : 0 < τ) (hσT : σ ≤ T) (M : ℕ) :
    ∃ N t, cost τ σ t true ≤ T ∧ M ≤ reach N t true := by
  obtain ⟨hc, hr⟩ := code_reach_attained hτ hσT M
  refine ⟨M, _, hc, ?_⟩
  rw [hr]; unfold codeReach; omega

/-- **Once the group exceeds what ties can reach, one feasible plan with the code reaches more
persons than every feasible set of ties** (`τ > 0`, `0 ≤ T`, `σ ≤ T`). -/
theorem code_beats_ties {T τ σ : ℝ} (hτ : 0 < τ) (hσT : σ ≤ T) (hT : 0 ≤ T) {N : ℕ}
    (hN : ⌊T / τ⌋₊ < N) :
    ∃ t', cost τ σ t' true ≤ T ∧
      ∀ t, cost τ σ t false ≤ T → reach N t false < reach N t' true := by
  obtain ⟨hc, hr⟩ := code_reach_attained hτ hσT N
  refine ⟨_, hc, fun t h => ?_⟩
  rw [hr]
  have := ties_reach_le (σ := σ) hτ hT N h
  unfold codeReach
  omega

end

end Unification.Anthro.Ritual.RitualReach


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
