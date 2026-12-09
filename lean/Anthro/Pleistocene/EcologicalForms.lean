/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Engine.GameChoice
import Mathlib.Tactic

/-!
# Ecological Dependence of Late Pleistocene Social Forms

Stylised model in the spirit of M. Singh & L. Glowacki (2022), "Human social organization during
the Late Pleistocene: Beyond the nomadic-egalitarian model", *Evolution and Human Behavior*
43(5): 418–431, doi `10.1016/j.evolhumbehav.2022.07.003`, combining the economic-defendability
criterion of R. Dyson-Hudson & E. A. Smith (1978), "Human Territoriality: An Ecological
Reassessment", *American Anthropologist* 80(1): 21–41, doi `10.1525/aa.1978.80.1.02a00020` (cf.),
with a storage-sedentism threshold and `Unification.Engine.GameChoice`.

## Ontology of agents

Persons act; societies are never agents. Each ecological parameter vector `EcoParams` determines
per-person net returns `personPayoff e f` under three organisational forms (`mobileBand`,
`seasonalAggregation`, `sedentaryStorage`), and the enclosure link tracks individual outside
options `outside : ι → ℝ` for persons `i : ι`.

## Main results

* `not_defendable_and_no_storage_blocks_sedentism` (`PROVED`): when a patch is neither
  economically defendable nor profitable to store and mobile foraging yields positive return,
  sedentary storage is strictly dominated by mobile foraging.
* `mobileBand_strictlyOptimal_iff`, `seasonalAggregation_strictlyOptimal_iff`,
  `sedentaryStorage_strictlyOptimal_iff` (`PROVED`): exact characterisations of the ecological
  parameter regions where each of the three forms is strictly optimal.
* `each_form_strictly_optimal_region` (`PROVED`): all three optimal regions are non-empty under
  `ValidEco`, with explicit ecological witnesses (low density/predictability for mobile bands;
  predictable seasonal pulses for seasonal aggregation; dense, predictable, economically
  defendable and storable patches for sedentary storage).
* `no_single_optimal_form` (`PROVED`): no single social form maximises per-person return across
  all valid ecological environments.
* `seasonal_pulse_beats_mobile_iff_gameChoice_switching` (`PROVED`): bridges the seasonal-pulse
  condition to `Unification.Engine.GameChoice.SeasonalGameFamily.switching_dominates_with_cost_iff`.
* `sedentary_enclosure_raises_extraction` (`PROVED`): bridges sedentism/storage-induced exit
  reduction to `Unification.Engine.GameChoice.enclosure_raises_extraction_exact` and
  `enclosure_strictly_raises_extraction`.
-/

namespace Anthro.Pleistocene.EcologicalForms

noncomputable section

open Unification.Engine.GameChoice

/-- Three stylised Late Pleistocene social organisations compared by per-person net return.
DEFINITION. -/
inductive SocialForm where
  | mobileBand
  | seasonalAggregation
  | sedentaryStorage
  deriving DecidableEq, Repr

instance : Fintype SocialForm where
  elems := {.mobileBand, .seasonalAggregation, .sedentaryStorage}
  complete f := by cases f <;> simp

/-- Ecological parameters faced by each person in a local environment. DEFINITION. -/
structure EcoParams where
  /-- Baseline patch resource density (`d ≥ 0`). -/
  density : ℝ
  /-- Spatiotemporal resource predictability (`p ∈ [0, 1]`). -/
  predictability : ℝ
  /-- Per-person cost of defending exclusive access to the patch (inverse defensibility, `≥ 0`). -/
  defenseCost : ℝ
  /-- Extra per-person harvest available during a predictable seasonal aggregation pulse (`≥ 0`). -/
  seasonalPulse : ℝ
  /-- Per-person coordination and travel cost of seasonal aggregation (`≥ 0`). -/
  aggCost : ℝ
  /-- Fraction/multiplier of predictable patch yield convertible into stored surplus (`≥ 0`). -/
  storageFactor : ℝ
  /-- Per-person fixed cost of sedentism, storage facilities, and hierarchy overhead (`≥ 0`). -/
  sedentaryCost : ℝ
  /-- Per-person net return from mobile foraging across dispersed patches (`> 0`). -/
  mobileReturn : ℝ

/-- Standing non-negativity and range conditions for an ecological parameter vector. DEFINITION. -/
def ValidEco (e : EcoParams) : Prop :=
  0 ≤ e.density ∧ 0 ≤ e.predictability ∧ e.predictability ≤ 1 ∧
  0 ≤ e.defenseCost ∧ 0 ≤ e.seasonalPulse ∧ 0 ≤ e.aggCost ∧
  0 ≤ e.storageFactor ∧ 0 ≤ e.sedentaryCost ∧ 0 < e.mobileReturn

/-- Net territorial return per person from exclusive access to a patch:
`density * predictability - defenseCost`. DEFINITION. -/
def territorialNet (e : EcoParams) : ℝ :=
  e.density * e.predictability - e.defenseCost

/-- Economic-defendability rule (cf. Dyson-Hudson & Smith 1978): defending exclusive access pays
when predictable patch density strictly exceeds defence cost. DEFINITION. -/
def EconomicallyDefendable (e : EcoParams) : Prop :=
  e.defenseCost < e.density * e.predictability

/-- Net storage return per person beyond direct patch harvest:
`storageFactor * (density * predictability) - sedentaryCost`. DEFINITION. -/
def storageNet (e : EcoParams) : ℝ :=
  e.storageFactor * (e.density * e.predictability) - e.sedentaryCost

/-- Storage condition for sedentism: stored-surplus yield strictly exceeds the fixed cost of
sedentism and storage facilities. DEFINITION. -/
def StoragePays (e : EcoParams) : Prop :=
  e.sedentaryCost < e.storageFactor * (e.density * e.predictability)

/-- Per-person net return under each of the three social forms in environment `e`.
DEFINITION / NAMED PREMISE (our stylised payoff model). -/
def personPayoff (e : EcoParams) : SocialForm → ℝ
  | .mobileBand => e.mobileReturn
  | .seasonalAggregation => e.mobileReturn + (e.predictability * e.seasonalPulse - e.aggCost)
  | .sedentaryStorage => territorialNet e + storageNet e

/-- Form `f` is strictly optimal in environment `e` if every distinct form yields strictly lower
per-person net return. DEFINITION. -/
def StrictlyOptimal (e : EcoParams) (f : SocialForm) : Prop :=
  ∀ f' : SocialForm, f' ≠ f → personPayoff e f' < personPayoff e f

/-- **PROVED.** When a patch is neither economically defendable nor profitable to store and mobile
foraging yields positive return, sedentary storage is strictly worse than mobile foraging. -/
theorem not_defendable_and_no_storage_blocks_sedentism (e : EcoParams)
    (hmob : 0 < e.mobileReturn)
    (hndef : ¬ EconomicallyDefendable e)
    (hnstor : ¬ StoragePays e) :
    personPayoff e .sedentaryStorage < personPayoff e .mobileBand := by
  have h1 : e.density * e.predictability ≤ e.defenseCost := le_of_not_gt hndef
  have h2 : e.storageFactor * (e.density * e.predictability) ≤ e.sedentaryCost := le_of_not_gt hnstor
  unfold personPayoff territorialNet storageNet
  linarith

/-- **PROVED.** Exact region where a mobile egalitarian band is strictly optimal: seasonal
aggregation does not cover its coordination cost, and sedentary storage yields less than mobile
foraging. -/
theorem mobileBand_strictlyOptimal_iff (e : EcoParams) :
    StrictlyOptimal e .mobileBand ↔
      e.predictability * e.seasonalPulse < e.aggCost ∧
      territorialNet e + storageNet e < e.mobileReturn := by
  constructor
  · intro hopt
    have hagg := hopt .seasonalAggregation (by decide)
    have hsed := hopt .sedentaryStorage (by decide)
    unfold personPayoff at hagg hsed
    exact ⟨by linarith, hsed⟩
  · rintro ⟨hagg, hsed⟩ f' hne
    cases f' with
    | mobileBand => exact absurd rfl hne
    | seasonalAggregation =>
      unfold personPayoff
      linarith
    | sedentaryStorage =>
      unfold personPayoff
      exact hsed

/-- **PROVED.** Exact region where seasonal aggregation is strictly optimal: the predictable
seasonal pulse strictly exceeds aggregation cost, and the combined mobile-plus-aggregation return
strictly exceeds year-round sedentary storage. -/
theorem seasonalAggregation_strictlyOptimal_iff (e : EcoParams) :
    StrictlyOptimal e .seasonalAggregation ↔
      e.aggCost < e.predictability * e.seasonalPulse ∧
      territorialNet e + storageNet e <
        e.mobileReturn + (e.predictability * e.seasonalPulse - e.aggCost) := by
  constructor
  · intro hopt
    have hmob := hopt .mobileBand (by decide)
    have hsed := hopt .sedentaryStorage (by decide)
    unfold personPayoff at hmob hsed
    exact ⟨by linarith, hsed⟩
  · rintro ⟨hagg, hsed⟩ f' hne
    cases f' with
    | mobileBand =>
      unfold personPayoff
      linarith
    | seasonalAggregation => exact absurd rfl hne
    | sedentaryStorage =>
      unfold personPayoff
      exact hsed

/-- **PROVED.** Exact region where sedentary storage is strictly optimal: territorial plus storage
net return strictly exceeds both mobile foraging and seasonal aggregation. -/
theorem sedentaryStorage_strictlyOptimal_iff (e : EcoParams) :
    StrictlyOptimal e .sedentaryStorage ↔
      e.mobileReturn < territorialNet e + storageNet e ∧
      e.mobileReturn + (e.predictability * e.seasonalPulse - e.aggCost) <
        territorialNet e + storageNet e := by
  constructor
  · intro hopt
    have hmob := hopt .mobileBand (by decide)
    have hagg := hopt .seasonalAggregation (by decide)
    unfold personPayoff at hmob hagg
    exact ⟨hmob, hagg⟩
  · rintro ⟨hmob, hagg⟩ f' hne
    cases f' with
    | mobileBand =>
      unfold personPayoff
      exact hmob
    | seasonalAggregation =>
      unfold personPayoff
      exact hagg
    | sedentaryStorage => exact absurd rfl hne

/-- **PROVED (comparative statics).** Holding other parameters fixed (`storageFactor ≥ 0`),
sedentary-storage payoff strictly rises with density (`predictability > 0`), strictly rises with
predictability (`density > 0`), and strictly rises as defence cost falls. -/
theorem sedentary_monotone_in_defendability (e : EcoParams) (hσ : 0 ≤ e.storageFactor) :
    (∀ d', 0 < e.predictability → e.density < d' →
      personPayoff e .sedentaryStorage <
        personPayoff { e with density := d' } .sedentaryStorage) ∧
    (∀ p', 0 < e.density → e.predictability < p' →
      personPayoff e .sedentaryStorage <
        personPayoff { e with predictability := p' } .sedentaryStorage) ∧
    (∀ c', c' < e.defenseCost →
      personPayoff e .sedentaryStorage <
        personPayoff { e with defenseCost := c' } .sedentaryStorage) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d' hp hd
    unfold personPayoff territorialNet storageNet
    dsimp only
    have hmul : e.density * e.predictability < d' * e.predictability :=
      mul_lt_mul_of_pos_right hd hp
    have hstor : e.storageFactor * (e.density * e.predictability) ≤
        e.storageFactor * (d' * e.predictability) :=
      mul_le_mul_of_nonneg_left hmul.le hσ
    linarith
  · intro p' hd hp
    unfold personPayoff territorialNet storageNet
    dsimp only
    have hmul : e.density * e.predictability < e.density * p' :=
      mul_lt_mul_of_pos_left hp hd
    have hstor : e.storageFactor * (e.density * e.predictability) ≤
        e.storageFactor * (e.density * p') :=
      mul_le_mul_of_nonneg_left hmul.le hσ
    linarith
  · intro c' hc
    unfold personPayoff territorialNet storageNet
    dsimp only
    linarith

/-- Witness environment with sparse, unpredictable resources (neither defendable nor storable,
no worthwhile seasonal pulse): mobile egalitarian band is strictly optimal. DEFINITION. -/
def sparseMobileEco : EcoParams where
  density := 1
  predictability := 1 / 4
  defenseCost := 2
  seasonalPulse := 1
  aggCost := 1
  storageFactor := 1 / 2
  sedentaryCost := 2
  mobileReturn := 3

/-- Witness environment with non-defendable baseline patches but a strong predictable seasonal
pulse: seasonal aggregation is strictly optimal. DEFINITION. -/
def pulsedSeasonalEco : EcoParams where
  density := 2
  predictability := 3 / 4
  defenseCost := 2
  seasonalPulse := 8
  aggCost := 1
  storageFactor := 1 / 2
  sedentaryCost := 2
  mobileReturn := 3

/-- Witness environment with dense, predictable, economically defendable and storable patches
(e.g., rich aquatic or mast-bearing locales): sedentary storage is strictly optimal. DEFINITION. -/
def richSedentaryEco : EcoParams where
  density := 10
  predictability := 9 / 10
  defenseCost := 2
  seasonalPulse := 4
  aggCost := 1
  storageFactor := 1
  sedentaryCost := 3
  mobileReturn := 3

/-- **PROVED.** Each of the three social forms is strictly optimal on a non-empty valid ecological
region: mobile bands where patches are neither economically defendable nor worth storing; seasonal
aggregation where pulses exceed aggregation cost without making year-round sedentism optimal; and
sedentary storage where patches are economically defendable and profitable to store. -/
theorem each_form_strictly_optimal_region :
    (∃ e : EcoParams, ValidEco e ∧ ¬ EconomicallyDefendable e ∧ ¬ StoragePays e ∧
      StrictlyOptimal e .mobileBand) ∧
    (∃ e : EcoParams, ValidEco e ∧ ¬ EconomicallyDefendable e ∧
      StrictlyOptimal e .seasonalAggregation) ∧
    (∃ e : EcoParams, ValidEco e ∧ EconomicallyDefendable e ∧ StoragePays e ∧
      StrictlyOptimal e .sedentaryStorage) := by
  refine ⟨⟨sparseMobileEco, ?_, ?_, ?_, ?_⟩,
          ⟨pulsedSeasonalEco, ?_, ?_, ?_⟩,
          ⟨richSedentaryEco, ?_, ?_, ?_, ?_⟩⟩
  · unfold ValidEco sparseMobileEco; norm_num
  · unfold EconomicallyDefendable sparseMobileEco; norm_num
  · unfold StoragePays sparseMobileEco; norm_num
  · rw [mobileBand_strictlyOptimal_iff]
    unfold territorialNet storageNet sparseMobileEco; norm_num
  · unfold ValidEco pulsedSeasonalEco; norm_num
  · unfold EconomicallyDefendable pulsedSeasonalEco; norm_num
  · rw [seasonalAggregation_strictlyOptimal_iff]
    unfold territorialNet storageNet pulsedSeasonalEco; norm_num
  · unfold ValidEco richSedentaryEco; norm_num
  · unfold EconomicallyDefendable richSedentaryEco; norm_num
  · unfold StoragePays richSedentaryEco; norm_num
  · rw [sedentaryStorage_strictlyOptimal_iff]
    unfold territorialNet storageNet richSedentaryEco; norm_num

/-- **PROVED (No single optimal form).** No single social organisation maximises per-person net
return across all valid ecological parameter vectors. -/
theorem no_single_optimal_form :
    ¬ ∃ f : SocialForm, ∀ e : EcoParams, ValidEco e →
      ∀ f' : SocialForm, personPayoff e f' ≤ personPayoff e f := by
  rintro ⟨f, hf⟩
  obtain ⟨⟨eM, hVM, _, _, hoptM⟩, ⟨eA, hVA, _, hoptA⟩, ⟨eS, hVS, _, _, hoptS⟩⟩ :=
    each_form_strictly_optimal_region
  cases f with
  | mobileBand =>
    have h1 := hf eA hVA .seasonalAggregation
    have h2 := hoptA .mobileBand (by decide)
    linarith
  | seasonalAggregation =>
    have h1 := hf eS hVS .sedentaryStorage
    have h2 := hoptS .seasonalAggregation (by decide)
    linarith
  | sedentaryStorage =>
    have h1 := hf eM hVM .mobileBand
    have h2 := hoptM .sedentaryStorage (by decide)
    linarith

/-! ## Spine Bridges to `Unification.Engine.GameChoice` -/

/-- Two-season game family induced by ecological environment `e` for a population of persons `ι`:
during dispersal, egalitarian foraging yields `e.mobileReturn` and hierarchy incurs overhead
`dispPenalty`; during aggregation, coordinated hierarchy captures the predictable seasonal pulse
`e.predictability * e.seasonalPulse` beyond egalitarian baseline `0`. DEFINITION. -/
def ecoSeasonalGame (e : EcoParams) (dispPenalty : ℝ) (ι : Type*) : SeasonalGameFamily ι where
  payoff _ s r :=
    match s, r with
    | .dispersal, .egalitarian => e.mobileReturn
    | .dispersal, .hierarchical => e.mobileReturn - dispPenalty
    | .aggregation, .egalitarian => 0
    | .aggregation, .hierarchical => e.predictability * e.seasonalPulse

/-- **PROVED (Spine bridge to `Unification.Engine.GameChoice`).** For every person `i : ι`,
seasonal switching in `ecoSeasonalGame e dispPenalty ι` at transition cost `e.aggCost` strictly
beats permanent egalitarianism if and only if seasonal aggregation strictly beats a mobile band
in `personPayoff` (`e.aggCost < e.predictability * e.seasonalPulse`). -/
theorem seasonal_pulse_beats_mobile_iff_gameChoice_switching {ι : Type*}
    (e : EcoParams) (dispPenalty : ℝ) (i : ι) :
    (ecoSeasonalGame e dispPenalty ι).annualPayoff e.aggCost i SeasonalGameFamily.alwaysEgalitarian <
      (ecoSeasonalGame e dispPenalty ι).annualPayoff e.aggCost i SeasonalGameFamily.seasonalSwitch ↔
      personPayoff e .mobileBand < personPayoff e .seasonalAggregation := by
  rw [(SeasonalGameFamily.switching_dominates_with_cost_iff
        (ecoSeasonalGame e dispPenalty ι) e.aggCost i).1]
  simp only [ecoSeasonalGame, personPayoff, sub_zero]
  constructor <;> intro h <;> linarith

/-- **PROVED (Spine bridge to `Unification.Engine.GameChoice`: sedentism, exit options, and
attainable inequality).** When sedentism and dependence on stored resources lower non-leaders'
exit outside options from `outside` to `outside'` (`outside' i ≤ outside i` for all `i ≠ leader`,
strictly for at least one non-leader `i₀`), the leader role's attainable extraction strictly rises
by exactly `lostOutsideValue leader outside outside'`. -/
theorem sedentary_enclosure_raises_extraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (leader : ι) (S : ℝ) (outside outside' : ι → ℝ)
    (hle : ∀ i, i ≠ leader → outside' i ≤ outside i)
    (hlt : ∃ i₀, i₀ ≠ leader ∧ outside' i₀ < outside i₀) :
    attainableExtraction leader S outside' - attainableExtraction leader S outside =
      lostOutsideValue leader outside outside' ∧
    attainableExtraction leader S outside < attainableExtraction leader S outside' :=
  ⟨enclosure_raises_extraction_exact leader S outside outside',
   enclosure_strictly_raises_extraction leader S outside outside' hle hlt⟩

end

end Anthro.Pleistocene.EcologicalForms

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
