/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Engine.GameChoice
import Anthro.Codes.MeasuredFlatness
import FortyTwo.GraeberWengrow.DawnOfEverything
import Mathlib.Tactic

/-!
# Seasonal Alternation and the Single-Season Snapshot

Formalises the snapshot-aliasing failure mode in M. Singh & L. Glowacki (2022), "Human social
organization during the Late Pleistocene: Beyond the nomadic-egalitarian model", *Evolution and
Human Behavior* 43(5): 418–431, doi `10.1016/j.evolhumbehav.2022.07.003`, connecting seasonal
political alternation (`Unification.Engine.GameChoice`, `FortyTwo.GraeberWengrow.DawnOfEverything`,
cf. Wengrow & Graeber 2015, doi `10.1111/1467-9655.12247`; Graeber & Wengrow 2021) to measured
flatness (`Anthro.Codes.MeasuredFlatness`).

## Ontology of agents

Persons act; societies are never agents. A seasonal regime specifies the rule set enacted by
persons in each season (`GameChoice.InstitutionalRegime`), and cross-seasonal status assigns each
person `i : Fin n` a two-coordinate vector `v : Fin 2 → ℝ` (dispersal-season status and
aggregation-season status).

## Sampling model

An observer conducts a single-season census by drawing one season `s : Season` with probability
`w s` (`0 ≤ w s`, `w .dispersal + w .aggregation = 1`) and observing the active rule set
`R.policy s`. Two regimes `R₁, R₂` are distinguished by that census on the event
`R₁.policy s ≠ R₂.policy s`.

## Main results

* `distinguishProb_alternating_vs_constant` (`PROVED`): a single-season census distinguishes an
  alternating regime from a fixed regime agreeing with it in season `s₁` with probability **equal
  to the weight `w s₂` of the other season**, and matches the fixed regime with probability `w s₁`.
* `distinguishProb_switching_vs_fixedEgalitarian` &
  `distinguishProb_switching_vs_fixedHierarchical` (`PROVED`): exact specialisation to
  `GameChoice.switchingRegime` versus `fixedEgalitarianRegime` (`w .aggregation`) and
  `fixedHierarchicalRegime` (`w .dispersal`).
* `repeated_census_strictly_improves_but_never_certain` (`PROVED`): under `SeasonWeight w`,
  `s₁ ≠ s₂`, alternating `R_alt` (`R_alt.policy s₁ ≠ R_alt.policy s₂`), `R_fix` fixed at
  `R_alt.policy s₁`, `0 < w s₁`, and `0 < w s₂`, the `k`-draw detection probability
  `1 - (matchProb)^k` equals `distinguishProb` at `k = 1`, remains strictly below `1` for every
  `k : ℕ`, and strictly increases with `k : ℕ`.
* `seasonal_census_reads_as_flat_over_strict_chain` & `seasonal_census_merges_flat_and_chain`
  (`PROVED`, via `Anthro.Codes.MeasuredFlatness`): a dispersal-season readout ignores
  aggregation-season status, so for `n ≥ 2` persons there is a strict cross-seasonal linear order
  whose dispersal-season readings are all equal and whose dispersal-season reading scores have
  Landau index `h = 0`.
* `graeber_wengrow_seasonal_nonabsorbing_and_snapshot_aliased` (`PROVED`, via
  `FortyTwo.GraeberWengrow.DawnOfEverything` & `Unification.Engine.GameChoice`): links
  non-absorbing seasonal switching to single-season archive underdetermination and two-season
  identification of menu multiplicity (`2 ≤ menu.card`).
-/

namespace Anthro.Pleistocene.SeasonalSnapshot

noncomputable section

open Finset
open Anthro.Codes.Landau
open Anthro.Codes.MeasuredFlatness

/-- Probability weights over the two seasons (`dispersal` and `aggregation`). DEFINITION. -/
def SeasonWeight (w : Unification.Engine.GameChoice.Season → ℝ) : Prop :=
  0 ≤ w .dispersal ∧ 0 ≤ w .aggregation ∧ w .dispersal + w .aggregation = 1

/-- Exact probability that a single-season census drawn with seasonal weights `w` observes
different active rule sets under regimes `R₁` and `R₂`. DEFINITION. -/
def distinguishProb (w : Unification.Engine.GameChoice.Season → ℝ)
    (R₁ R₂ : Unification.Engine.GameChoice.InstitutionalRegime) : ℝ :=
  ∑ s : Unification.Engine.GameChoice.Season, if R₁.policy s ≠ R₂.policy s then w s else 0

/-- Exact probability that a single-season census drawn with seasonal weights `w` observes
identical active rule sets under regimes `R₁` and `R₂`. DEFINITION. -/
def matchProb (w : Unification.Engine.GameChoice.Season → ℝ)
    (R₁ R₂ : Unification.Engine.GameChoice.InstitutionalRegime) : ℝ :=
  ∑ s : Unification.Engine.GameChoice.Season, if R₁.policy s = R₂.policy s then w s else 0

private lemma sum_season (f : Unification.Engine.GameChoice.Season → ℝ) :
    (∑ s : Unification.Engine.GameChoice.Season, f s) = f .dispersal + f .aggregation := by
  have h : (Finset.univ : Finset Unification.Engine.GameChoice.Season) =
      {.dispersal, .aggregation} := rfl
  rw [h, Finset.sum_pair (by decide)]

/-- **PROVED.** Under any valid seasonal probability distribution `w`, the distinguishing and
matching probabilities of a single-season census sum to `1`. -/
theorem distinguishProb_add_matchProb
    {w : Unification.Engine.GameChoice.Season → ℝ} (hw : SeasonWeight w)
    (R₁ R₂ : Unification.Engine.GameChoice.InstitutionalRegime) :
    distinguishProb w R₁ R₂ + matchProb w R₁ R₂ = 1 := by
  unfold distinguishProb matchProb
  rw [← Finset.sum_add_distrib, sum_season]
  have hpoint : ∀ s : Unification.Engine.GameChoice.Season,
      (if R₁.policy s ≠ R₂.policy s then w s else 0) +
      (if R₁.policy s = R₂.policy s then w s else 0) = w s := by
    intro s
    by_cases h : R₁.policy s = R₂.policy s <;> simp [h]
  rw [hpoint .dispersal, hpoint .aggregation]
  exact hw.2.2

/-- **PROVED (Exact single-season distinguishing probability).** Suppose `R_alt` alternates between
two distinct organisations across the two seasons (`R_alt.policy s₁ ≠ R_alt.policy s₂` for
`s₁ ≠ s₂`) and `R_fix` stays constant at `R_alt.policy s₁` in both seasons. Then a single-season
census drawn with weights `w` distinguishes `R_alt` from `R_fix` with probability **equal to
`w s₂`** (the weight of the other season), and reads `R_alt` as `R_fix` with probability `w s₁`. -/
theorem distinguishProb_alternating_vs_constant
    (w : Unification.Engine.GameChoice.Season → ℝ)
    (R_alt R_fix : Unification.Engine.GameChoice.InstitutionalRegime)
    {s₁ s₂ : Unification.Engine.GameChoice.Season}
    (hne_s : s₁ ≠ s₂)
    (halt : R_alt.policy s₁ ≠ R_alt.policy s₂)
    (hfix : ∀ s, R_fix.policy s = R_alt.policy s₁) :
    distinguishProb w R_alt R_fix = w s₂ ∧ matchProb w R_alt R_fix = w s₁ := by
  unfold distinguishProb matchProb
  rw [sum_season, sum_season]
  cases s₁ <;> cases s₂
  · exact absurd rfl hne_s
  · have h1 : R_alt.policy .dispersal = R_fix.policy .dispersal := (hfix .dispersal).symm
    have h2 : R_alt.policy .aggregation ≠ R_fix.policy .aggregation := by
      rw [hfix .aggregation]; exact halt.symm
    simp [h1, h2]
  · have h1 : R_alt.policy .aggregation = R_fix.policy .aggregation := (hfix .aggregation).symm
    have h2 : R_alt.policy .dispersal ≠ R_fix.policy .dispersal := by
      rw [hfix .dispersal]; exact halt.symm
    simp [h1, h2]
  · exact absurd rfl hne_s

/-- **PROVED.** Against a permanently egalitarian band (`fixedEgalitarianRegime`), a single-season
census distinguishes `switchingRegime` with probability `w .aggregation` and misreads it as
permanently egalitarian with probability `w .dispersal`. -/
theorem distinguishProb_switching_vs_fixedEgalitarian
    (w : Unification.Engine.GameChoice.Season → ℝ) :
    distinguishProb w Unification.Engine.GameChoice.switchingRegime
        Unification.Engine.GameChoice.fixedEgalitarianRegime = w .aggregation ∧
    matchProb w Unification.Engine.GameChoice.switchingRegime
        Unification.Engine.GameChoice.fixedEgalitarianRegime = w .dispersal :=
  distinguishProb_alternating_vs_constant w
    Unification.Engine.GameChoice.switchingRegime
    Unification.Engine.GameChoice.fixedEgalitarianRegime
    (s₁ := .dispersal) (s₂ := .aggregation)
    (by decide) (by decide) (fun _ => rfl)

/-- **PROVED.** Against a permanently hierarchical regime (`fixedHierarchicalRegime`), a
single-season census distinguishes `switchingRegime` with probability `w .dispersal` and misreads
it as permanently hierarchical with probability `w .aggregation`. -/
theorem distinguishProb_switching_vs_fixedHierarchical
    (w : Unification.Engine.GameChoice.Season → ℝ) :
    distinguishProb w Unification.Engine.GameChoice.switchingRegime
        Unification.Engine.GameChoice.fixedHierarchicalRegime = w .dispersal ∧
    matchProb w Unification.Engine.GameChoice.switchingRegime
        Unification.Engine.GameChoice.fixedHierarchicalRegime = w .aggregation :=
  distinguishProb_alternating_vs_constant w
    Unification.Engine.GameChoice.switchingRegime
    Unification.Engine.GameChoice.fixedHierarchicalRegime
    (s₁ := .aggregation) (s₂ := .dispersal)
    (by decide) (by decide) (fun _ => rfl)

/-- Probability of observing at least one distinguishing season across `k` independent draws from
seasonal weights `w`. DEFINITION. -/
def repeatedDistinguishProb (w : Unification.Engine.GameChoice.Season → ℝ)
    (R₁ R₂ : Unification.Engine.GameChoice.InstitutionalRegime) (k : ℕ) : ℝ :=
  1 - (matchProb w R₁ R₂) ^ k

/-- **PROVED.** Under `SeasonWeight w`, `s₁ ≠ s₂`, alternating `R_alt`
(`R_alt.policy s₁ ≠ R_alt.policy s₂`), `R_fix` fixed at `R_alt.policy s₁`, `0 < w s₁`, and
`0 < w s₂`:
1. At `k = 1`, `repeatedDistinguishProb` coincides with `distinguishProb`.
2. For every `k : ℕ`, the detection probability remains strictly below `1` (the aliasing event
   occurs with positive probability `(w s₁)^k`).
3. For every `k : ℕ`, each additional independent seasonal census strictly increases detection
   probability. -/
theorem repeated_census_strictly_improves_but_never_certain
    {w : Unification.Engine.GameChoice.Season → ℝ} (hw : SeasonWeight w)
    (R_alt R_fix : Unification.Engine.GameChoice.InstitutionalRegime)
    {s₁ s₂ : Unification.Engine.GameChoice.Season}
    (hne_s : s₁ ≠ s₂)
    (halt : R_alt.policy s₁ ≠ R_alt.policy s₂)
    (hfix : ∀ s, R_fix.policy s = R_alt.policy s₁)
    (hs₁_pos : 0 < w s₁) (hs₂_pos : 0 < w s₂) :
    repeatedDistinguishProb w R_alt R_fix 1 = distinguishProb w R_alt R_fix ∧
    (∀ k : ℕ, repeatedDistinguishProb w R_alt R_fix k < 1) ∧
    (∀ k : ℕ, repeatedDistinguishProb w R_alt R_fix k <
      repeatedDistinguishProb w R_alt R_fix (k + 1)) := by
  have hdm := distinguishProb_alternating_vs_constant w R_alt R_fix hne_s halt hfix
  have hsum : w s₁ + w s₂ = 1 := by
    cases s₁ <;> cases s₂
    · exact absurd rfl hne_s
    · exact hw.2.2
    · linarith [hw.2.2]
    · exact absurd rfl hne_s
  have hlt1 : w s₁ < 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold repeatedDistinguishProb
    rw [pow_one, hdm.2, hdm.1]
    linarith
  · intro k
    unfold repeatedDistinguishProb
    rw [hdm.2]
    have hpow : 0 < (w s₁) ^ k := pow_pos hs₁_pos k
    linarith
  · intro k
    unfold repeatedDistinguishProb
    rw [hdm.2, pow_succ]
    have hpow : 0 < (w s₁) ^ k := pow_pos hs₁_pos k
    have hmul : (w s₁) ^ k * w s₁ < (w s₁) ^ k * 1 :=
      mul_lt_mul_of_pos_left hlt1 hpow
    linarith

/-! ## Connection to `Anthro.Codes.MeasuredFlatness` (Sampled Census Reads as Flat) -/

/-- A dispersal-season status readout on two-coordinate cross-seasonal status vectors
`v : Fin 2 → ℝ` (coordinate `0` = dispersal-season display status, coordinate `1` =
aggregation-season office/rank): reads only coordinate `0`. DEFINITION. -/
def dispersalSeasonReadout (v : Fin 2 → ℝ) : ℝ := v 0

/-- **PROVED.** The dispersal-season census readout ignores the aggregation-season coordinate `1`
in the sense of `Anthro.Codes.MeasuredFlatness.Ignores`. -/
theorem dispersalSeasonReadout_ignores_aggregation :
    Ignores dispersalSeasonReadout (1 : Fin 2) := by
  intro v a
  unfold dispersalSeasonReadout
  simp [Function.update_of_ne]

/-- **PROVED (Tie to `Anthro.Codes.MeasuredFlatness`).** For any `n ≥ 2` persons, baseline status
`v₀`, and one-point-per-contest scoring rule `o`, there exists a cross-seasonal status profile
`x : Fin n → (Fin 2 → ℝ)` that is a strict linear order (`StrictMono x`), yet yields identical
dispersal-season census readings for every pair of persons so that the dispersal-season reading
scores `readingScore o (dispersalSeasonReadout ∘ x)` have Landau hierarchy index `h = 0`. -/
theorem seasonal_census_reads_as_flat_over_strict_chain
    (v₀ : Fin 2 → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {o : ℝ → ℝ → ℝ} (ho : ∀ a b, o a b + o b a = 1) :
    ∃ x : Fin n → (Fin 2 → ℝ),
      StrictMono x ∧
      (∀ i j, dispersalSeasonReadout (x i) = dispersalSeasonReadout (x j)) ∧
      landau n (readingScore o (dispersalSeasonReadout ∘ x)) = 0 := by
  obtain ⟨x, hx, hr⟩ := hidden_chain dispersalSeasonReadout_ignores_aggregation v₀ n
  exact ⟨x, hx, hr, (draw_score_landau_zero hn ho (r := dispersalSeasonReadout ∘ x) hr).2⟩

/-- **PROVED (Tie to `Anthro.Codes.MeasuredFlatness`).** A genuinely flat group (tied in both
seasons) and a strictly ordered cross-seasonal group of size `n` produce identical
dispersal-season census readings. -/
theorem seasonal_census_merges_flat_and_chain (v₀ : Fin 2 → ℝ) (n : ℕ) :
    ∃ flat chain : Fin n → (Fin 2 → ℝ),
      (∀ i j, flat i = flat j) ∧ StrictMono chain ∧
      ∀ i, dispersalSeasonReadout (flat i) = dispersalSeasonReadout (chain i) :=
  flat_vs_chain dispersalSeasonReadout_ignores_aggregation v₀ n

/-! ## Connection to Graeber–Wengrow Seasonal Politics -/

/-- **PROVED (Tie to `FortyTwo.GraeberWengrow.DawnOfEverything` &
`Unification.Engine.GameChoice`).**
1. In the Graeber–Wengrow seasonal-switching relation (`DawnOfEverything.seasonalStep`), neither
   `.egalitarian` nor `.hierarchical` is an absorbing state.
2. In `Unification.Engine.GameChoice`, single-season observation aliases `switchingRegime` to
   `fixedEgalitarianRegime` (in `.dispersal`) and to `fixedHierarchicalRegime` (in `.aggregation`),
   despite distinct menus.
3. Observing both distinct seasons certifies `2 ≤ switchingRegime.menu.card`. -/
theorem graeber_wengrow_seasonal_nonabsorbing_and_snapshot_aliased {ι : Type*}
    (F : Unification.Engine.GameChoice.SeasonalGameFamily ι) :
    (¬ FortyTwo.GraeberWengrow.DawnOfEverything.IsAbsorbing
        FortyTwo.GraeberWengrow.DawnOfEverything.seasonalStep .egalitarian ∧
     ¬ FortyTwo.GraeberWengrow.DawnOfEverything.IsAbsorbing
        FortyTwo.GraeberWengrow.DawnOfEverything.seasonalStep .hierarchical) ∧
    (Unification.Engine.GameChoice.fixedEgalitarianRegime.menu ≠
        Unification.Engine.GameChoice.switchingRegime.menu ∧
      Unification.Engine.GameChoice.observeSeason F .dispersal
        Unification.Engine.GameChoice.fixedEgalitarianRegime =
      Unification.Engine.GameChoice.observeSeason F .dispersal
        Unification.Engine.GameChoice.switchingRegime) ∧
    (Unification.Engine.GameChoice.fixedHierarchicalRegime.menu ≠
        Unification.Engine.GameChoice.switchingRegime.menu ∧
      Unification.Engine.GameChoice.observeSeason F .aggregation
        Unification.Engine.GameChoice.fixedHierarchicalRegime =
      Unification.Engine.GameChoice.observeSeason F .aggregation
        Unification.Engine.GameChoice.switchingRegime) ∧
    2 ≤ Unification.Engine.GameChoice.switchingRegime.menu.card := by
  have hna := FortyTwo.GraeberWengrow.DawnOfEverything.switching_excludes_absorbing
    FortyTwo.GraeberWengrow.DawnOfEverything.seasonalStep_is_switching
  have hss := Unification.Engine.GameChoice.single_season_record_underdetermines_menu F
  have hcard := Unification.Engine.GameChoice.two_season_switch_identifies_multiplicity
    Unification.Engine.GameChoice.switchingRegime
    (s₁ := .dispersal) (s₂ := .aggregation) (by decide)
  exact ⟨hna, hss.2, hss.1, hcard⟩

end

end Anthro.Pleistocene.SeasonalSnapshot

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
