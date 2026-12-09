/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The flat bound, and how hierarchy changes it

R. I. M. Dunbar (1993), "Coevolution of neocortical size, group size and language in humans",
*Behavioral and Brain Sciences* 16(4):681–694. The same time-budget arithmetic (a person can
keep `N` ties iff `N ≤ ⌊T/τ⌋`) is in the Demography time-budget module of the public 42
repository; it is restated here for the flat group, where each of `N` persons keeps `N - 1`
ties, so the flat group size is `⌊T/τ⌋ + 1`.
*Behavioral and Brain Sciences* 16(4):681–694. The same time-budget arithmetic (ties feasible iff
`N ≤ ⌊T/τ⌋`) is in the Demography time-budget module of the public 42 repository; it is restated
here for the flat group.

Each person has social time `T ≥ 0` per period and must spend `τ > 0` per period on each tie
they keep.

## The flat case

In a flat group of `N` everyone keeps a tie to everyone else: `N - 1` ties each. Cohesion here
means every pair is tied.

* `flat_feasible_iff`, `flat_max`: a flat group of `N` is within everyone's budget iff
  `N ≤ ⌊T/τ⌋ + 1`; the largest is exactly `⌊T/τ⌋ + 1`, linear in `T/τ`.

## A hierarchy

In a `b`-ary hierarchy of depth `d`, the persons at level `i` (`0 ≤ i ≤ d`) are indexed by paths
`Fin i → Fin b` from the top (`Person b d`); each keeps a tie to their superior (if `i > 0`) and
to their `b` subordinates (if `i < d`), and no others. Cohesion here means connected through
chains of ties of length at most `2d` (up to a common superior and down), not every pair tied.

* `hierarchy_cohesive`: for `b ≥ 1`, under `(b + 1)·τ ≤ T` the hierarchy is within everyone's
  budget and `(b - 1)·|Person b d| + 1 = b^(d+1)` (for `b ≥ 2` this is
  `(b^(d+1) - 1)/(b - 1)` persons; at `b = 1` the quotient is undefined and the hierarchy has
  `d + 1` persons).
* `card_person`: the hierarchy has `treeSize b d = 1 + b + ⋯ + b^d` persons;
  `treeSize_mul`: for `b ≥ 1`, `(b - 1)·treeSize b d + 1 = b^(d+1)`.
* `hierarchy_cohesive`: under `(b + 1)·τ ≤ T` the hierarchy is within everyone's budget and has
  `(b^(d+1) - 1)/(b - 1)` persons.
* `card_person`: the hierarchy has `treeSize b d = 1 + b + ⋯ + b^d` persons;
  `treeSize_mul`: `(b - 1)·treeSize b d + 1 = b^(d+1)`.
* `tree_feasible_of`: if `(b + 1)·τ ≤ T` every person is within budget, at every depth;
  `tree_feasible_iff`: for `d ≥ 2` that condition is also necessary, so the widest feasible span
  is `b = ⌊T/τ⌋ - 1` (`widest_span`).
* `tree_reaches`: for `b ≥ 2` within budget, every target size `N` is reached at depth
  `⌈log_b N⌉`, under the same per-person budget.
* `tree_flat_ratio`: the exact ratio of hierarchy size to the flat maximum is
  `(b^(d+1) - 1) / ((b - 1)(⌊T/τ⌋ + 1))`, exponential in depth.
* `tree_beats_flat`: with `⌊T/τ⌋ ≥ 3` and the widest span, depth `2` already exceeds the flat
  maximum; `3` is tight.

The reading that the time-budget group-size limit is the flat, code-free special case of human
group size is THESIS.
-/

namespace Unification.Anthro.Scaling.FlatBound

open Finset

/-! ## Flat -/

/-- A flat group of `N`: each keeps `N - 1` ties. -/
def FlatFeasible (T τ : ℝ) (N : ℕ) : Prop := ((N : ℝ) - 1) * τ ≤ T

/-- **The flat bound.** -/
theorem flat_feasible_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) :
    FlatFeasible T τ N ↔ N ≤ ⌊T / τ⌋₊ + 1 := by
  unfold FlatFeasible
  have h1 : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hN]; ring
  rw [h1, ← le_div_iff₀ hτ, ← Nat.le_floor_iff (div_nonneg hT hτ.le)]
  omega

theorem flat_max {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) :
    FlatFeasible T τ (⌊T / τ⌋₊ + 1) ∧
      ∀ N, 1 ≤ N → FlatFeasible T τ N → N ≤ ⌊T / τ⌋₊ + 1 :=
  ⟨(flat_feasible_iff hT hτ (by omega)).2 le_rfl,
    fun _ hN h => (flat_feasible_iff hT hτ hN).1 h⟩

/-! ## Hierarchy -/

/-- Persons of a `b`-ary hierarchy of depth `d`: a level `i ≤ d` and a path of `i` choices. -/
abbrev Person (b d : ℕ) := Σ i : Fin (d + 1), (Fin i → Fin b)

/-- Persons in a `b`-ary hierarchy of depth `d`, counted level by level. -/
def treeSize (b d : ℕ) : ℕ := ∑ i ∈ range (d + 1), b ^ i

theorem card_person (b d : ℕ) : Fintype.card (Person b d) = treeSize b d := by
  rw [Fintype.card_sigma, treeSize, ← Fin.sum_univ_eq_sum_range]
  simp

theorem treeSize_succ (b d : ℕ) : treeSize b (d + 1) = b * treeSize b d + 1 := by
  unfold treeSize
  rw [sum_range_succ' (fun i => b ^ i), mul_sum]
  simp [pow_succ']

/-- **Closed form**: `(b - 1)·treeSize + 1 = b^(d+1)`. -/
theorem treeSize_mul {b : ℕ} (hb : 1 ≤ b) (d : ℕ) : (b - 1) * treeSize b d + 1 = b ^ (d + 1) := by
  induction d with
  | zero =>
    rw [show treeSize b 0 = 1 by simp [treeSize], mul_one, zero_add, pow_one]; omega
  | succ d ih =>
    rw [treeSize_succ, pow_succ]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

theorem pow_le_treeSize (b d : ℕ) : b ^ d ≤ treeSize b d := by
  unfold treeSize
  exact single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

theorem treeSize_mono (b : ℕ) {d e : ℕ} (h : d ≤ e) : treeSize b d ≤ treeSize b e := by
  unfold treeSize
  exact sum_le_sum_of_subset (range_subset_range.2 (by omega))

/-- Ties kept by a person at level `i` of a depth-`d` hierarchy: superior plus subordinates. -/
def ties (b d i : ℕ) : ℕ := (if 0 < i then 1 else 0) + (if i < d then b else 0)

/-- Every person is within budget. -/
def TreeFeasible (T τ : ℝ) (b d : ℕ) : Prop := ∀ i ≤ d, (ties b d i : ℝ) * τ ≤ T

theorem ties_le (b d i : ℕ) : ties b d i ≤ b + 1 := by
  unfold ties; split_ifs <;> omega

/-- **Feasible whenever `(b + 1)·τ ≤ T`.** -/
theorem tree_feasible_of {T τ : ℝ} (hτ : 0 < τ) {b : ℕ} (h : ((b : ℝ) + 1) * τ ≤ T) (d : ℕ) :
    TreeFeasible T τ b d := by
  intro i _
  have : (ties b d i : ℝ) ≤ b + 1 := by exact_mod_cast ties_le b d i
  nlinarith

/-- **... and for depth at least two, only then.** -/
theorem tree_feasible_iff {T τ : ℝ} (hτ : 0 < τ) {b d : ℕ} (hd : 2 ≤ d) :
    TreeFeasible T τ b d ↔ ((b : ℝ) + 1) * τ ≤ T := by
  constructor
  · intro h
    have := h 1 (by omega)
    have e : ties b d 1 = b + 1 := by
      have h1 : (0 : ℕ) < 1 := by omega
      have h2 : 1 < d := by omega
      unfold ties; simp only [h1, h2, ↓reduceIte]; omega
    rw [e] at this
    push_cast at this
    exact this
  · exact fun h => tree_feasible_of hτ h d

/-- **The widest feasible span** at depth `≥ 2` is `⌊T/τ⌋ - 1`. -/
theorem widest_span {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {b d : ℕ} (hd : 2 ≤ d) :
    TreeFeasible T τ b d ↔ b + 1 ≤ ⌊T / τ⌋₊ := by
  rw [tree_feasible_iff hτ hd, Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]
  push_cast; rfl

/-- **Any target size is reached at finite depth within the budget** (`b ≥ 2`): depth
`⌈log_b N⌉` suffices. -/
theorem tree_reaches {T τ : ℝ} (hτ : 0 < τ) {b : ℕ} (hb : 2 ≤ b) (h : ((b : ℝ) + 1) * τ ≤ T)
    (N : ℕ) : TreeFeasible T τ b (Nat.clog b N) ∧ N ≤ treeSize b (Nat.clog b N) :=
  ⟨tree_feasible_of hτ h _, (Nat.le_pow_clog (by omega) N).trans (pow_le_treeSize _ _)⟩

/-- **The exact ratio to the flat maximum.** For any span `b ≥ 2` within budget, the depth-`d`
hierarchy is feasible and its size divided by the flat maximum `⌊T/τ⌋ + 1` is exactly
`(b^(d+1) - 1) / ((b - 1)(⌊T/τ⌋ + 1))`. -/
theorem tree_flat_ratio {T τ : ℝ} (hτ : 0 < τ) {b : ℕ} (hb : 2 ≤ b)
    (hbud : ((b : ℝ) + 1) * τ ≤ T) (d : ℕ) :
    TreeFeasible T τ b d ∧
      (treeSize b d : ℝ) / ((⌊T / τ⌋₊ : ℝ) + 1) =
        ((b : ℝ) ^ (d + 1) - 1) / (((b : ℝ) - 1) * ((⌊T / τ⌋₊ : ℝ) + 1)) := by
  refine ⟨tree_feasible_of hτ hbud d, ?_⟩
  have h := treeSize_mul (b := b) (by omega) d
  have hc : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h' : ((b : ℝ) - 1) * treeSize b d + 1 = (b : ℝ) ^ (d + 1) := by
    rw [← hc]; exact_mod_cast h
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hm : ((⌊T / τ⌋₊ : ℝ) + 1) ≠ 0 := by positivity
  rw [← h', div_eq_div_iff hm (mul_ne_zero hb1 hm)]
  ring

/-- **Hierarchy beats flat at depth two.** With `m = ⌊T/τ⌋ ≥ 3` and the widest span `m - 1`,
every hierarchy of depth `d ≥ 2` is feasible and strictly larger than the flat maximum `m + 1`. -/
theorem tree_beats_flat {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hm : 3 ≤ ⌊T / τ⌋₊) {d : ℕ}
    (hd : 2 ≤ d) :
    TreeFeasible T τ (⌊T / τ⌋₊ - 1) d ∧ ⌊T / τ⌋₊ + 1 < treeSize (⌊T / τ⌋₊ - 1) d := by
  refine ⟨(widest_span hT hτ hd).2 (by omega), ?_⟩
  refine lt_of_lt_of_le ?_ (treeSize_mono _ hd)
  generalize ⌊T / τ⌋₊ = m at hm ⊢
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 3 := ⟨m - 3, by omega⟩
  simp only [treeSize, sum_range_succ, sum_range_zero]
  rw [show c + 3 - 1 = c + 2 by omega]
  nlinarith

/-- **The hierarchy is cohesive at its closed-form size.** Under `(b + 1)·τ ≤ T` every person
of the depth-`d` hierarchy is within budget, and the hierarchy has `(b^(d+1) - 1)/(b - 1)`
persons for `b ≥ 2`, stated for `b ≥ 1` as `(b - 1)·|Person b d| + 1 = b^(d+1)` (at `b = 1` the
quotient is undefined). Cohesion here is the per-person budget;
persons, stated as `(b - 1)·|Person b d| + 1 = b^(d+1)`. Cohesion here is the per-person budget;
connection through chains of ties is not formalised. -/
theorem hierarchy_cohesive {T τ : ℝ} (hτ : 0 < τ) {b : ℕ} (hb : 1 ≤ b)
    (h : ((b : ℝ) + 1) * τ ≤ T) (d : ℕ) :
    TreeFeasible T τ b d ∧ (b - 1) * Fintype.card (Person b d) + 1 = b ^ (d + 1) :=
  ⟨tree_feasible_of hτ h d, by rw [card_person]; exact treeSize_mul hb d⟩

/-- **`3` is tight**: at `⌊T/τ⌋ = 2` the widest span is `1` (a chain) and depth two gives
exactly the flat maximum `3`. -/
theorem tree_beats_flat_tight : treeSize (2 - 1) 2 = 2 + 1 := by decide

end Unification.Anthro.Scaling.FlatBound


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
