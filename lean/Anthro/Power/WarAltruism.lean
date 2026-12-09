/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.GroupCompetition

/-!
# Intergroup war and the spread of a costly altruistic trait

S. Bowles (2009), "Did warfare among ancestral hunter-gatherers affect the evolution of human
social behaviors?", *Science* 324(5932):1293–1298, doi 10.1126/science.1168112, asks whether
lethal intergroup conflict was frequent enough, and groups genetically different enough, for a
costly altruistic trait to spread. The model here plugs war into the between-group competition
model of `Anthro.SocialStructure.GroupCompetition`; it follows the logic of Bowles's argument but
is not a transcription of his equations [verify the exact form of his condition].

## War as between-group competition

Each generation a group is drawn into a war with probability `κ` (war frequency). Winning adds
`1` to each member's fitness and losing subtracts `1`: an additive win/loss shock, a stylised
stand-in for the winner taking the loser's territory (it is not extinction of the loser with
multiplicative doubling of the winner). A group
whose share of altruists is `Z_g` wins with probability `1/2 + λ·(Z_g - z̄)` (`λ` = how much
altruists raise the chance of winning; keeping this in `[0, 1]` is a modelling assumption that no
proof below uses). Altruists pay a cost `c`. An individual's expected fitness is then

`w i = w₀ - c·z i + κ·(P_win·(+1) + (1 - P_win)·(-1))`, i.e. `w₀ - c·z i + 2κλ·(Z_g - z̄)`

(`warFitness_eq`): war is between-group competition of strength `β = 2κλ`.

## Results

* `war_altruism_rises_iff`: the trait's mean rises iff `c·Var(z) < 2κλ·Var_between`.
* `war_altruism_rises_iff_fst`: writing `F_ST = Var_between / Var(z)` (`fst`), it rises iff
  `c < 2κλ·F_ST`.
* `critical_war_frequency`: with `λ, F_ST > 0` it rises iff `κ > c / (2λ·F_ST)`; wars must be
  more frequent than that.

Every result assumes positive mean fitness (`w̄ > 0`); without it the sign of the Price
equation flips.
* `no_war_no_altruism`: with `κ = 0` (no war) and `c > 0`, `Var(z) > 0`, the trait does not rise.

All results are one-generation (a Price-equation step) statements. Whether past war rates and
`F_ST` values met the condition is an empirical question this file does not address.
-/

namespace Unification.Anthro.Power.WarAltruism

open Finset Unification.Anthro.Price Unification.Anthro.SocialStructure

variable {ι γ : Type*} [DecidableEq γ]

/-- Expected fitness under war: `κ` war frequency, win probability `1/2 + λ·(Z_g - z̄)`, and an
additive shock of `+1` for a win and `-1` for a loss. -/
noncomputable def warFitness (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (z : ι → ℝ) (w₀ c κ lam : ℝ)
    (i : ι) : ℝ :=
  w₀ - c * z i + κ * (2 * (1 / 2 + lam * (groupMean s q grp z (grp i) - wMean s q z)) - 1)

/-- **War is between-group competition of strength `2κλ`.** -/
theorem warFitness_eq (s : Finset ι) (q : ι → ℝ) (grp : ι → γ) (z : ι → ℝ)
    (w₀ c κ lam : ℝ) :
    warFitness s q grp z w₀ c κ lam = competitionFitness s q grp z w₀ (2 * κ * lam) c := by
  funext i
  unfold warFitness competitionFitness
  ring

/-- **War and altruism.** With positive mean fitness, the altruistic trait's mean rises iff
`c·Var(z) < 2κλ·Var_between`. -/
theorem war_altruism_rises_iff {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c κ lam : ℝ)
    (hw : 0 < wMean s q (warFitness s q grp z w₀ c κ lam)) :
    0 < traitChange s q (warFitness s q grp z w₀ c κ lam) z z ↔
      c * wVar s q z < 2 * κ * lam * wVar G (groupWeight s q grp) (groupMean s q grp z) := by
  rw [warFitness_eq] at hw ⊢
  exact cooperation_rises_iff hgrp hq hq0 z w₀ (2 * κ * lam) c hw

/-- Share of the trait's variance that lies between groups (`F_ST`). -/
noncomputable def fst (s : Finset ι) (G : Finset γ) (q : ι → ℝ) (grp : ι → γ) (z : ι → ℝ) :
    ℝ :=
  wVar G (groupWeight s q grp) (groupMean s q grp z) / wVar s q z

/-- **`F_ST` form.** If `Var(z) > 0`, the trait rises iff `c < 2κλ·F_ST`. -/
theorem war_altruism_rises_iff_fst {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c κ lam : ℝ)
    (hw : 0 < wMean s q (warFitness s q grp z w₀ c κ lam)) (hvar : 0 < wVar s q z) :
    0 < traitChange s q (warFitness s q grp z w₀ c κ lam) z z ↔
      c < 2 * κ * lam * fst s G q grp z := by
  rw [war_altruism_rises_iff hgrp hq hq0 z w₀ c κ lam hw, fst, mul_div_assoc', lt_div_iff₀ hvar]

/-- **Critical war frequency.** If `λ > 0`, `F_ST > 0`, `Var(z) > 0` and `w̄ > 0`, the trait rises
iff wars are more frequent than `c / (2λ·F_ST)`. -/
theorem critical_war_frequency {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c κ lam : ℝ)
    (hw : 0 < wMean s q (warFitness s q grp z w₀ c κ lam)) (hvar : 0 < wVar s q z)
    (hlam : 0 < lam) (hF : 0 < fst s G q grp z) :
    0 < traitChange s q (warFitness s q grp z w₀ c κ lam) z z ↔
      c / (2 * lam * fst s G q grp z) < κ := by
  rw [war_altruism_rises_iff_fst hgrp hq hq0 z w₀ c κ lam hw hvar,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **No war, no altruism.** With `κ = 0`, `c > 0` and `Var(z) > 0`, the costly trait does not
rise. -/
theorem no_war_no_altruism {s : Finset ι} {G : Finset γ} {grp : ι → γ}
    (hgrp : ∀ i ∈ s, grp i ∈ G) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (z : ι → ℝ) (w₀ c lam : ℝ)
    (hw : 0 < wMean s q (warFitness s q grp z w₀ c 0 lam)) (hc : 0 < c)
    (hvar : 0 < wVar s q z) :
    ¬ 0 < traitChange s q (warFitness s q grp z w₀ c 0 lam) z z := by
  rw [war_altruism_rises_iff hgrp hq hq0 z w₀ c 0 lam hw]
  have := mul_pos hc hvar
  simp only [mul_zero, zero_mul]
  linarith

end Unification.Anthro.Power.WarAltruism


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
