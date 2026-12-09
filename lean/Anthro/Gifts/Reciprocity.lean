/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Legibility.Segmentary
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generalised and balanced reciprocity across social distance (stylised)

M. D. Sahlins (1972), *Stone Age Economics*, Chicago: Aldine–Atherton, ch. 5. Generalised
reciprocity (giving without reckoning the return) prevails among close kin; balanced reciprocity
(an equivalent return, soon) at greater distance.

Stylised model. A person considers giving `g > 0` (worth `g` to the receiver, costing the giver
`c > 0`) to someone whose closest shared ancestor with them is `j + 1` generations up (the
segment level of `Anthro/Legibility/Segmentary.lean`, imported). A return comes later, with
discount `δ ∈ (0, 1]`, and with probability `ρ^j`, `0 < ρ < 1` (NAMED PREMISE: the chance that
an open debt is honoured shrinks by the factor `ρ` with each level of distance).
The person gives without asking for an immediate return iff `δ·ρ^j·g ≥ c`.

## Results

* `generous_anti`: if a person gives freely at distance `j'`, they do at every `j ≤ j'`:
  generosity declines with distance.
* `generous_iff_log`: exactly, they give freely at distance `j` iff
  `j ≤ log(c/(δ g)) / log ρ`.
* `freeCircle_eq_group`: if a person gives freely at distance `J` but not `J + 1`, the persons
  they give to freely are exactly the segment whose ancestor is `J + 1` generations up.
  `freeCircle_card`: in a uniform tree with `b` children per node that circle has exactly
  `b^(J+1)` persons, the giver included.

Beyond the threshold, exchange must be balanced (an immediate return). The reading that
Sahlins's sectors of reciprocity track lineage distance is THESIS.
-/

namespace Unification.Anthro.Gifts.Reciprocity

open Finset Unification.Anthro.Legibility.Segmentary

noncomputable section

/-- Gives freely (generalised reciprocity) at distance `j`. -/
def GivesFreely (δ ρ g c : ℝ) (j : ℕ) : Prop := c ≤ δ * ρ ^ j * g

/-- **Generosity declines with distance.** -/
theorem generous_anti {δ ρ g c : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg : 0 ≤ g)
    {j j' : ℕ} (hjj : j ≤ j') (h : GivesFreely δ ρ g c j') : GivesFreely δ ρ g c j := by
  unfold GivesFreely at *
  have : ρ ^ j' ≤ ρ ^ j := pow_le_pow_of_le_one hρ0 hρ1 hjj
  have := mul_le_mul_of_nonneg_left this hδ
  nlinarith [mul_le_mul_of_nonneg_right this hg]

/-- **The exact distance threshold.** -/
theorem generous_iff_log {δ ρ g c : ℝ} (hδ : 0 < δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hg : 0 < g)
    (hc : 0 < c) (j : ℕ) :
    GivesFreely δ ρ g c j ↔ (j : ℝ) ≤ Real.log (c / (δ * g)) / Real.log ρ := by
  unfold GivesFreely
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hdg : 0 < δ * g := mul_pos hδ hg
  rw [le_div_iff_of_neg hlog]
  have e : δ * ρ ^ j * g = ρ ^ j * (δ * g) := by ring
  rw [e, ← div_le_iff₀ hdg, ← Real.log_le_log_iff (div_pos hc hdg) (pow_pos hρ0 j),
    Real.log_pow]

open Classical in
/-- The persons to whom `x` gives freely: those at some distance `j` (shared ancestor `j + 1`
generations up) at which `x` gives freely. -/
def freeCircle {P V : Type*} [Fintype P] (L : Lineage P V) (δ ρ g c : ℝ) (x : P) : Finset P :=
  univ.filter fun y => ∃ j, GivesFreely δ ρ g c j ∧ L.anc (j + 1) y = L.anc (j + 1) x

/-- **The circle of free giving is a segment.** If `x` gives freely at distance `J` but not at
`J + 1`, the circle is exactly the segment whose ancestor is `J + 1` generations up. -/
theorem freeCircle_eq_group {P V : Type*} [Fintype P] [DecidableEq V] (L : Lineage P V)
    {δ ρ g c : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg : 0 ≤ g) {J : ℕ}
    (hJ : GivesFreely δ ρ g c J) (hJ1 : ¬ GivesFreely δ ρ g c (J + 1)) (x : P) :
    freeCircle L δ ρ g c x = group L (J + 1) x := by
  ext y
  rw [mem_group]
  simp only [freeCircle, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hy⟩
    have hjJ : j ≤ J := by
      by_contra hc
      exact hJ1 (generous_anti hδ hρ0 hρ1 hg (by omega) hj)
    exact anc_eq_of_le L (by omega) hy
  · intro hy
    exact ⟨J, hJ, hy⟩

/-- **Its size in a uniform tree**: `b^(J+1)` persons, the giver included. -/
theorem freeCircle_card {D b J : ℕ} {δ ρ g c : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hg : 0 ≤ g) (hJD : J + 1 ≤ D) (hJ : GivesFreely δ ρ g c J)
    (hJ1 : ¬ GivesFreely δ ρ g c (J + 1)) (x : Fin D → Fin b) :
    #(freeCircle (uniform D b) δ ρ g c x) = b ^ (J + 1) := by
  rw [freeCircle_eq_group _ hδ hρ0 hρ1 hg hJ hJ1, card_uniform_group hJD]

/-- Witness: `δ = 1`, `ρ = 1/2`, `g = 8`, `c = 1`: gives freely at distances `0..3`, not `4`. -/
theorem witness : GivesFreely 1 (1/2) 8 1 3 ∧ ¬ GivesFreely 1 (1/2) 8 1 4 := by
  unfold GivesFreely; norm_num

end

end Unification.Anthro.Gifts.Reciprocity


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
