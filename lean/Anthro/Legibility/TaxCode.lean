/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Legibility: a ruler can tax only what the code can see

J. C. Scott (1998), *Seeing Like a State: How Certain Schemes to Improve the Human Condition Have
Failed*, Yale University Press (digital edition doi 10.12987/9780300128789). A producer's activity is a vector over `d`
coordinates (crops, trades, herds, plots). The officials who assess tax (persons) record only the
coordinates in the code `M` (a cadastre, a census category, a register of names), and can tax
only those.

Stylised model. Coordinate `i` carries output `s i ≥ 0`. A producer can move a unit of activity
out of a measured coordinate `i` into an unmeasured one `j₀ ∉ M` at private cost `κ i` per unit
(the effort of re-tooling, hiding, travelling); output itself is unchanged by the move. Tax `τ`
falls on output still in measured coordinates.

## Results

* `shift_iff`: moving all of coordinate `i` beats keeping it (for `s i > 0`) **iff `τ > κ i`**;
  for `τ > κ i` moving everything is the unique best fraction, for `τ < κ i` moving nothing is.
* `measuredBase_le`, `measuredBase_lt_iff`: the sum of `kept` over `M` is at most the base
  before, strictly iff some measured coordinate with output has `κ i < τ`. These are facts about
  `∑ kept` alone and do not mention where moved output goes.
* `totalOutput_after`: total output is unchanged by the response.
* `recorded_after`, `recorded_after_lt_iff`: when moved output lands in `j₀ ∉ M`, what the
  register records after the response is `∑ kept`, and it falls strictly iff some recorded
  coordinate with output has `κ i < τ`.
* `add_coordinate_revenue`: adding coordinate `j ∉ M` to the code raises revenue by exactly
  `τ·s j` if `κ j ≥ τ` and by nothing otherwise; so it raises revenue iff `τ > 0`, `s j > 0` and
  `κ j ≥ τ` (the coordinate's reallocation margin `κ j - τ` is non-negative).

Readings about state simplification (Scott's high-modernist schemes) are THESIS here.
-/

namespace Unification.Anthro.Legibility.TaxCode

open Finset

noncomputable section

/-! ## One coordinate -/

/-- Producer's net income from a measured coordinate with output `s` when a fraction `θ` is moved
out: kept output is taxed at `τ`, moved output costs `κ` per unit. -/
def coordIncome (τ κ s θ : ℝ) : ℝ := (1 - θ) * s * (1 - τ) + θ * s * (1 - κ)

/-- **Exact shifting threshold.** For `s > 0`: moving everything beats keeping everything iff
`τ > κ`; if `τ > κ`, every `θ ∈ [0,1)` does strictly worse than `θ = 1`; if `τ < κ`, every
`θ ∈ (0,1]` does strictly worse than `θ = 0`. -/
theorem shift_iff {τ κ s : ℝ} (hs : 0 < s) :
    (coordIncome τ κ s 0 < coordIncome τ κ s 1 ↔ κ < τ) ∧
    (κ < τ → ∀ θ, θ < 1 → coordIncome τ κ s θ < coordIncome τ κ s 1) ∧
    (τ < κ → ∀ θ, 0 < θ → coordIncome τ κ s θ < coordIncome τ κ s 0) := by
  unfold coordIncome
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h θ hθ => ?_, fun h θ hθ => ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [mul_pos (sub_pos.2 hθ) (mul_pos hs (sub_pos.2 h))]
  · nlinarith [mul_pos hθ (mul_pos hs (sub_pos.2 h))]

/-- **The response is a best response.** For `s ≥ 0`, the fraction
`if κ < τ then 1 else 0` maximises `coordIncome` over `θ ∈ [0,1]`. -/
theorem best_response {τ κ s : ℝ} (hs : 0 ≤ s) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    coordIncome τ κ s θ ≤ coordIncome τ κ s (if κ < τ then 1 else 0) := by
  unfold coordIncome
  split_ifs with h
  · nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (mul_nonneg hs (sub_pos.2 h).le)]
  · push Not at h
    nlinarith [mul_nonneg hθ0 (mul_nonneg hs (sub_nonneg.2 h))]

/-! ## The whole producer -/

variable {d : ℕ}

open Classical in
/-- Output a coordinate keeps in the measured base after producers respond (tie: no move). -/
def kept (τ : ℝ) (κ s : Fin d → ℝ) (i : Fin d) : ℝ := if κ i < τ then 0 else s i

/-- `kept` is the output left in place by the best response of `best_response`. -/
theorem kept_eq_best (τ : ℝ) (κ s : Fin d → ℝ) (i : Fin d) :
    kept τ κ s i = (1 - if κ i < τ then 1 else 0) * s i := by
  unfold kept; split_ifs <;> ring

/-- Measured base before producers respond. -/
def baseBefore (M : Finset (Fin d)) (s : Fin d → ℝ) : ℝ := ∑ i ∈ M, s i

/-- Measured base after producers respond. -/
def measuredBase (τ : ℝ) (M : Finset (Fin d)) (κ s : Fin d → ℝ) : ℝ := ∑ i ∈ M, kept τ κ s i

/-- Revenue. -/
def revenue (τ : ℝ) (M : Finset (Fin d)) (κ s : Fin d → ℝ) : ℝ := τ * measuredBase τ M κ s

open Classical in
/-- Output by coordinate after the response: moved output lands in `j₀ ∉ M`. -/
def after (τ : ℝ) (M : Finset (Fin d)) (κ s : Fin d → ℝ) (j₀ : Fin d) (i : Fin d) : ℝ :=
  (if i ∈ M then kept τ κ s i else s i) +
    (if i = j₀ then ∑ k ∈ M, (s k - kept τ κ s k) else 0)

/-- **The sum of `kept` over `M` is at most the base before** (`s ≥ 0`). This compares `∑ kept`
with `∑ s` only; what the register records after the response is `recorded_after`. -/
theorem measuredBase_le {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    measuredBase τ M κ s ≤ baseBefore M s := by
  unfold measuredBase baseBefore kept
  apply sum_le_sum
  intro i _
  split_ifs
  · exact hs i
  · exact le_rfl

/-- **Strictly, iff some measured coordinate with output is cheap to move.** -/
theorem measuredBase_lt_iff {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    measuredBase τ M κ s < baseBefore M s ↔ ∃ i ∈ M, κ i < τ ∧ 0 < s i := by
  unfold measuredBase baseBefore
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∀ i ∈ M, kept τ κ s i = s i := by
      intro i hi
      unfold kept
      split_ifs with hk
      · exact (le_antisymm (hne i hi hk) (hs i)).symm
      · rfl
    rw [sum_congr rfl this] at h
    exact lt_irrefl _ h
  · rintro ⟨i, hi, hk, hpos⟩
    apply sum_lt_sum
    · intro j _
      unfold kept; split_ifs
      · exact hs j
      · exact le_rfl
    · exact ⟨i, hi, by unfold kept; simp only [hk, ↓reduceIte]; exact hpos⟩

/-- **Total output is unchanged** by the response (an accounting identity: output is moved, not
destroyed). -/
theorem totalOutput_after {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} {j₀ : Fin d} :
    ∑ i, after τ M κ s j₀ i = ∑ i, s i := by
  classical
  unfold after
  rw [sum_add_distrib, sum_ite_eq' univ j₀]
  simp only [mem_univ, ↓reduceIte]
  rw [sum_ite]
  have hM : univ.filter (· ∈ M) = M := by ext; simp
  rw [hM, sum_sub_distrib, ← sum_filter_add_sum_filter_not univ (· ∈ M) s, hM]
  ring

/-- **The code sees only the measured base.** When moved output lands in `j₀ ∉ M`, the output the
code records after the response is exactly `measuredBase`. With `totalOutput_after` and
`measuredBase_lt_iff`: the recorded base falls while total output stays the same. -/
theorem recorded_after {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} {j₀ : Fin d}
    (hj₀ : j₀ ∉ M) : ∑ i ∈ M, after τ M κ s j₀ i = measuredBase τ M κ s := by
  unfold after measuredBase
  apply sum_congr rfl
  intro i hi
  have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
  simp only [hi, hne, ↓reduceIte, add_zero]

/-- **What the register records falls, strictly iff some recorded coordinate is cheap to move.**
When moved output lands in an unrecorded coordinate `j₀ ∉ M` and `s ≥ 0`, the output recorded in
`M` after the response is below the base before it iff some `i ∈ M` has `κ i < τ` and
`s i > 0`. -/
theorem recorded_after_lt_iff {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} {j₀ : Fin d}
    (hj₀ : j₀ ∉ M) (hs : ∀ i, 0 ≤ s i) :
    ∑ i ∈ M, after τ M κ s j₀ i < baseBefore M s ↔ ∃ i ∈ M, κ i < τ ∧ 0 < s i := by
  rw [recorded_after hj₀]
  exact measuredBase_lt_iff hs

/-- **Adding a coordinate to the code.** For `j ∉ M`, revenue rises by exactly `τ·kept j`, which
is `τ·s j` if `κ j ≥ τ` and `0` otherwise. With `τ > 0` it rises iff `s j > 0` and `κ j ≥ τ`. -/
theorem add_coordinate_revenue {τ : ℝ} {M : Finset (Fin d)} {κ s : Fin d → ℝ} {j : Fin d}
    (hj : j ∉ M) :
    revenue τ (insert j M) κ s - revenue τ M κ s = τ * kept τ κ s j ∧
      (0 < τ → (revenue τ M κ s < revenue τ (insert j M) κ s ↔ 0 < s j ∧ τ ≤ κ j)) := by
  have hdiff : revenue τ (insert j M) κ s - revenue τ M κ s = τ * kept τ κ s j := by
    unfold revenue measuredBase
    rw [sum_insert hj]; ring
  refine ⟨hdiff, fun hτ => ?_⟩
  rw [← sub_pos, hdiff]
  unfold kept
  split_ifs with hk
  · simp only [mul_zero, lt_irrefl, false_iff, not_and, not_le]
    exact fun _ => hk
  · rw [mul_pos_iff_of_pos_left hτ]
    exact ⟨fun h => ⟨h, not_lt.1 hk⟩, fun h => h.1⟩

end

end Unification.Anthro.Legibility.TaxCode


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
