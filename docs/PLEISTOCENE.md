# Late Pleistocene Social Organisation Beyond the Nomadic-Egalitarian Model

Lean library: [`lean/Anthro/Pleistocene/`](../lean/Anthro/Pleistocene/), aggregator
[`lean/Anthro/Pleistocene.lean`](../lean/Anthro/Pleistocene.lean). Namespaces:
`Anthro.Pleistocene.EcologicalForms`, `Anthro.Pleistocene.SeasonalSnapshot`,
`Anthro.Pleistocene.SampleBias`, and `Anthro.Pleistocene.EgalitarianEquilibrium`.
Build with `cd lean && nice -n 10 lake build Anthro.Pleistocene`.

Primary source: M. Singh & L. Glowacki (2022), "Human social organization during the Late
Pleistocene: Beyond the nomadic-egalitarian model", *Evolution and Human Behavior* 43(5): 418–431,
doi [`10.1016/j.evolhumbehav.2022.07.003`](https://doi.org/10.1016/j.evolhumbehav.2022.07.003)
(verified on Crossref).

Every module ends with a kernel axiom audit (`Lean.collectAxioms`) and is listed in
[`lean/FortyTwoAudit.lean`](../lean/FortyTwoAudit.lean): every declaration depends only on
`[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`,
and zero custom axioms.

**Scope and ontology of agents.** Human societies only. Persons act throughout; societies, bands,
and polities are never agents in any theorem statement. Payoffs are per-person net returns,
outside options belong to individuals (`outside : ι → ℝ`), and reverse-dominance coalitions are
formed by individual participation choices.

---

## Status legend

* **PROVED** — machine-checked Lean 4 theorem whose exact mathematical statement matches the claim
  in the row.
* **CONDITIONAL** — machine-checked theorem holding under explicit named model premises listed in
  the row.
* **NAMED PREMISE** — structural assumption of our stylised model, stated explicitly so its role
  is visible.
* **DEFINITION** — formal mathematical definition of a concept or model object; not a derived
  result.
* **ILLUSTRATION** — concrete finite parameter witness illustrating a theorem; not a general proof.
* **BRIDGE** — classical or upstream result imported or instantiated faithfully with its source.
* **THESIS** — empirical, archaeological, or ethnographic claim that deductive mathematics does
  not prove.

---

## Links to Existing Modules Used and Referenced

### Directly imported and used

* [`Unification.Engine.GameChoice`](https://github.com/todd866/nine-fourths) (upstream `whole`
  package): seasonal switching payoffs (`SeasonalGameFamily`, `switching_dominates_with_cost_iff`),
  single-season archive underdetermination (`InstitutionalRegime`, `observeSeason`,
  `single_season_record_underdetermines_menu`, `two_season_switch_identifies_multiplicity`), and
  exit-bounded extraction / enclosure (`attainableExtraction`, `exit_caps_leader_take`,
  `enclosure_raises_extraction_exact`, `enclosure_strictly_raises_extraction`).
* [`Unification.Anthro.Price`](https://github.com/todd866/nine-fourths) (upstream `whole`
  package): exact weighted-covariance Price identity (`wMean`, `wCov`, `descendantMean`,
  `price_equation_div`, `transmissionTerm_faithful`, `wCov_zero_of_eq_on_support`).
* [`lean/Anthro/Power/ReverseDominance.lean`](../lean/Anthro/Power/ReverseDominance.lean)
  ([`docs/POWER.md`](POWER.md) §2): reverse-dominance participation game (`Params`, `kmin`,
  `Winning`, `Stable`, `dominatePayoff`, `additive_winning_iff`, `kmin_pivotal`,
  `stable_winning_eq_kmin`, `stable_winning_iff`, `empty_coalition_stable`).
* [`lean/Anthro/States/FlatPower.lean`](../lean/Anthro/States/FlatPower.lean)
  ([`docs/STATES.md`](STATES.md) §4): capped display readouts (`shown`, `Flat`,
  `displays_flat_iff_responds`).
* [`lean/Anthro/Codes/MeasuredFlatness.lean`](../lean/Anthro/Codes/MeasuredFlatness.lean)
  ([`docs/CODES.md`](CODES.md) §6): multi-coordinate status measurement ignoring an axis
  (`Ignores`, `hidden_chain`, `flat_vs_chain`, `draw_score_landau_zero`) and Landau's index
  (`Anthro.Codes.Landau.landau`).
* [`lean/FortyTwo/GraeberWengrow/DawnOfEverything.lean`](../lean/FortyTwo/GraeberWengrow/DawnOfEverything.lean)
  ([`docs/GRAEBER_WENGROW.md`](GRAEBER_WENGROW.md) §2): non-absorbing seasonal political switching
  (`IsAbsorbing`, `seasonalStep`, `seasonalStep_is_switching`, `switching_excludes_absorbing`).
* [`lean/FortyTwo/Bridge/Historiography.lean`](../lean/FortyTwo/Bridge/Historiography.lean):
  non-random survival filtering (`PreservationOperator`, `drowned_coast_preservation_bias`,
  `archive_bias_invariant_under_sampling_effort`).

### Referenced by concept

* **Measured flatness (`Anthro.Codes.MeasuredFlatness`)**: this library imports and uses
  [`Anthro.Codes.MeasuredFlatness`](../lean/Anthro/Codes/MeasuredFlatness.lean) directly to prove
  that a single-season sampled census yields equal dispersal-season readings whose reading scores
  have Landau index `h = 0` over a strict cross-seasonal order.
* **Multilevel aggregation group-size threshold**: the group-size seasonality threshold is not in
  this revision. `EcologicalForms.seasonalAggregation_strictlyOptimal_iff`
  (`aggCost < predictability * seasonalPulse`) captures when predictable seasonal pulses make
  seasonal aggregation strictly preferable to permanent dispersal for each person.

---

## Declaration and Label Table

### 1. Ecological Dependence of Social Forms (`Anthro.Pleistocene.EcologicalForms`)

Stylised per-person payoff model motivated by Singh & Glowacki (2022), using the economic-
defendability rule (cf. R. Dyson-Hudson & E. A. Smith 1978, "Human Territoriality: An Ecological
Reassessment", *American Anthropologist* 80(1): 21–41, doi `10.1525/aa.1978.80.1.02a00020`) and a
storage-sedentism threshold, bridged to `Unification.Engine.GameChoice`.

| Declaration | Statement in words | Label | Source / Note |
|---|---|---|---|
| `SocialForm`, `EcoParams`, `ValidEco`, `territorialNet`, `EconomicallyDefendable`, `storageNet`, `StoragePays`, `StrictlyOptimal` | Three social forms (`mobileBand`, `seasonalAggregation`, `sedentaryStorage`), ecological parameters `(density, predictability, defenseCost, seasonalPulse, aggCost, storageFactor, sedentaryCost, mobileReturn)`, economic-defendability predicate `defenseCost < density * predictability`, and storage predicate `sedentaryCost < storageFactor * (density * predictability)` | `DEFINITION` | Stylised model; cf. Dyson-Hudson & Smith (1978); Singh & Glowacki (2022) |
| `personPayoff` | Per-person net return for each of the three social forms as a function of `EcoParams` | `DEFINITION` | Our additive per-person payoff model |
| `not_defendable_and_no_storage_blocks_sedentism` | When `0 < mobileReturn`, `¬ EconomicallyDefendable e`, and `¬ StoragePays e`, sedentary storage yields strictly less than mobile foraging | `PROVED` | Follows from `personPayoff` |
| `mobileBand_strictlyOptimal_iff` | `StrictlyOptimal e .mobileBand` iff `predictability * seasonalPulse < aggCost` and `territorialNet e + storageNet e < mobileReturn` | `PROVED` | Exact region characterisation |
| `seasonalAggregation_strictlyOptimal_iff` | `StrictlyOptimal e .seasonalAggregation` iff `aggCost < predictability * seasonalPulse` and `territorialNet e + storageNet e < mobileReturn + (predictability * seasonalPulse - aggCost)` | `PROVED` | Exact region characterisation |
| `sedentaryStorage_strictlyOptimal_iff` | `StrictlyOptimal e .sedentaryStorage` iff `territorialNet e + storageNet e` strictly exceeds both `mobileReturn` and `mobileReturn + (predictability * seasonalPulse - aggCost)` | `PROVED` | Exact region characterisation |
| `sedentary_monotone_in_defendability` | For `0 ≤ storageFactor`, sedentary-storage payoff strictly increases with density (`0 < predictability`), predictability (`0 < density`), and falling defence cost | `PROVED` | Comparative statics of `personPayoff` |
| `sparseMobileEco`, `pulsedSeasonalEco`, `richSedentaryEco` | Concrete valid ecological parameter witnesses for the three regimes | `ILLUSTRATION` | Witnesses for `each_form_strictly_optimal_region` |
| `each_form_strictly_optimal_region` | Each of the three forms is strictly optimal in a non-empty valid parameter region (mobile band with `¬ EconomicallyDefendable ∧ ¬ StoragePays`; seasonal aggregation with `¬ EconomicallyDefendable`; sedentary storage with `EconomicallyDefendable ∧ StoragePays`) | `PROVED` | From `*_strictlyOptimal_iff` + witnesses |
| `no_single_optimal_form` | No single `f : SocialForm` maximises `personPayoff e` over all `ValidEco e` | `PROVED` | Consequence of `each_form_strictly_optimal_region` |
| `ecoSeasonalGame` | Two-season `GameChoice.SeasonalGameFamily` induced by `EcoParams` | `DEFINITION` | Bridge to `Unification.Engine.GameChoice` |
| `seasonal_pulse_beats_mobile_iff_gameChoice_switching` | For any person `i`, seasonal switching in `ecoSeasonalGame` at cost `aggCost` strictly beats permanent egalitarianism iff `personPayoff e .mobileBand < personPayoff e .seasonalAggregation` | `PROVED` | Uses `GameChoice.SeasonalGameFamily.switching_dominates_with_cost_iff` |
| `enclosure_raises_extraction` | Lowering non-leaders' exit outside options (`outside' i ≤ outside i` for all `i ≠ leader`, strictly for some `i₀ ≠ leader`) raises the leader role's attainable extraction strictly and by exactly `lostOutsideValue` | `BRIDGE` | Uses `GameChoice.enclosure_raises_extraction_exact`, `enclosure_strictly_raises_extraction` |
| Late Pleistocene human populations were not universally nomadic-egalitarian; productive habitats favoured territoriality, storage, sedentism, and inequality | Archaeological and palaeoecological claim | `THESIS` | Singh & Glowacki (2022) |

---

### 2. Seasonal Alternation and the Single-Season Snapshot (`Anthro.Pleistocene.SeasonalSnapshot`)

Single-season sampling model tying seasonal alternation to `Unification.Engine.GameChoice`,
`Anthro.Codes.MeasuredFlatness`, and `FortyTwo.GraeberWengrow.DawnOfEverything` (cf. Wengrow &
Graeber 2015, doi `10.1111/1467-9655.12247`; Graeber & Wengrow 2021; Singh & Glowacki 2022).

| Declaration | Statement in words | Label | Source / Note |
|---|---|---|---|
| `SeasonWeight`, `distinguishProb`, `matchProb`, `repeatedDistinguishProb` | Valid seasonal probability weights (`0 ≤ w s`, sum `1`), single-season distinguishing and matching probabilities between two `InstitutionalRegime`s, and `k`-draw independent detection probability `1 - (matchProb)^k` | `DEFINITION` | Our two-season census sampling model |
| `distinguishProb_add_matchProb` | Under `SeasonWeight w`, `distinguishProb w R₁ R₂ + matchProb w R₁ R₂ = 1` | `PROVED` | Partition of events on `Season` |
| `distinguishProb_alternating_vs_constant` | If `R_alt` alternates (`R_alt.policy s₁ ≠ R_alt.policy s₂` for `s₁ ≠ s₂`) and `R_fix` stays constant at `R_alt.policy s₁`, a single-season census distinguishes them with probability **exactly `w s₂`** (the weight of the other season) and matches with probability `w s₁` | `PROVED` | Exact single-season census lemma |
| `distinguishProb_switching_vs_fixedEgalitarian` | Single-season census distinguishes `switchingRegime` from `fixedEgalitarianRegime` with probability `w .aggregation` and misreads it as fixed egalitarian with probability `w .dispersal` | `PROVED` | Specialisation of `distinguishProb_alternating_vs_constant` |
| `distinguishProb_switching_vs_fixedHierarchical` | Single-season census distinguishes `switchingRegime` from `fixedHierarchicalRegime` with probability `w .dispersal` and misreads it as fixed hierarchical with probability `w .aggregation` | `PROVED` | Specialisation of `distinguishProb_alternating_vs_constant` |
| `repeated_census_strictly_improves_but_never_certain` | Under `SeasonWeight w`, `s₁ ≠ s₂`, alternating `R_alt` (`R_alt.policy s₁ ≠ R_alt.policy s₂`), `R_fix` fixed at `R_alt.policy s₁`, `0 < w s₁`, and `0 < w s₂`, `repeatedDistinguishProb` equals `distinguishProb` at `k = 1`, stays strictly `< 1` for every `k : ℕ`, and strictly rises in `k : ℕ` | `PROVED` | Exact geometric detection bound |
| `dispersalSeasonReadout` | Projection of two-season status vector `v : Fin 2 → ℝ` onto dispersal-season status `v 0` | `DEFINITION` | Connects to `Anthro.Codes.MeasuredFlatness` |
| `dispersalSeasonReadout_ignores_aggregation` | `dispersalSeasonReadout` satisfies `MeasuredFlatness.Ignores · 1` | `PROVED` | Projection omits coordinate `1` |
| `seasonal_census_reads_as_flat_over_strict_chain` | For every `n ≥ 2`, baseline `v₀`, and one-point-per-contest rule `o`, there is a strict linear order `x : Fin n → (Fin 2 → ℝ)` whose dispersal-season census readings are all equal, so those reading scores have Landau index `h = 0` | `PROVED` | Uses `MeasuredFlatness.hidden_chain`, `draw_score_landau_zero` |
| `seasonal_census_merges_flat_and_chain` | A completely flat group and a strictly ranked cross-seasonal group of size `n` produce identical dispersal-season census readings | `PROVED` | Uses `MeasuredFlatness.flat_vs_chain` |
| `graeber_wengrow_seasonal_nonabsorbing_and_snapshot_aliased` | Neither `.egalitarian` nor `.hierarchical` is absorbing under `DawnOfEverything.seasonalStep`; each single-season cut aliases `switchingRegime` to the matching fixed regime despite distinct menus; observing both seasons certifies `2 ≤ switchingRegime.menu.card` | `PROVED` | Uses `DawnOfEverything.switching_excludes_absorbing`, `GameChoice.single_season_record_underdetermines_menu`, `two_season_switch_identifies_multiplicity` |
| Specific Late Pleistocene archaeological sites represent seasonal aggregation phases of alternating societies | Archaeological interpretation | `THESIS` | Wengrow & Graeber (2015); Graeber & Wengrow (2021) |

---

### 3. Habitat Selection Bias in the Ethnographic Sample (`Anthro.Pleistocene.SampleBias`)

General and two-stratum selection-bias lemmas linking `Unification.Anthro.Price` (Price 1970,
doi `10.1038/227520a0`) and `FortyTwo.Bridge.Historiography.PreservationOperator` to Singh &
Glowacki (2022)'s critique of using recent foragers as a Late Pleistocene template.

| Declaration | Statement in words | Label | Source / Note |
|---|---|---|---|
| `uncondFormProb`, `sampledFormProb`, `selectionBias`, `subsetCondMean`, `twoStratumUncond`, `twoStratumSampled`, `marginalPreservationOp` | Unconditional and retention-weighted form prevalences, exact selection bias, subset conditional mean, two-stratum (marginal vs. productive) mixture formulas, and `PreservationOperator` instantiation | `DEFINITION` | Mixture sampling model |
| `selection_bias_eq_cov_div_mean` | In any finite habitat mixture with `∑ q = 1` and `wMean s q ret ≠ 0`, `selectionBias s q ret prob f = wCov s q ret (fun h => prob h f) / wMean s q ret` | `PROVED` | Via `Unification.Anthro.Price.price_equation_div` + `transmissionTerm_faithful` |
| `selection_bias_zero_of_habitat_independent` | In any finite habitat mixture with `∑ q = 1` and `wMean s q ret ≠ 0`, if `prob h f` is constant on the support of `q`, `selectionBias s q ret prob f = 0` | `PROVED` | Via `wCov_zero_of_eq_on_support` |
| `subset_conditioning_bias_eq` | For any marginal subset `M ⊆ s` with `0 < W_M < 1`, `P(f \| M) - P(f) = (1 - W_M) * (P(f \| M) - P(f \| s \ M))` | `PROVED` | Exact finite-mixture conditioning identity |
| `subset_conditioning_bias_zero_iff` | Under `0 < W_M < 1`, `P(f \| M) - P(f) = 0` iff `P(f \| M) = P(f \| s \ M)` | `PROVED` | Exact vanishing condition |
| `twoStratum_selection_bias_eq` | With prior marginal share `qM` and retention rates `sM, sR` (`qM * sM + (1 - qM) * sR ≠ 0`), `sampled - uncond = (qM * (1 - qM) * (sM - sR) / (qM * sM + (1 - qM) * sR)) * (pM f - pR f)` | `PROVED` | Exact disproportionate-sampling bias |
| `twoStratum_selection_bias_zero_iff` | For `0 < qM < 1` and `0 ≤ sR < sM`, bias for form `f` vanishes iff `pM f = pR f` | `PROVED` | From `twoStratum_selection_bias_eq` |
| `twoStratum_distribution_unbiased_iff` | For `0 < qM < 1` and `0 ≤ sR < sM`, sampled and unconditional distributions match for all forms `f` iff form is independent of habitat (`∀ f, pM f = pR f`) | `PROVED` | Full-distribution independence iff |
| `marginal_conditioning_bias_eq` | Pure marginal conditioning (`sM = 1, sR = 0`) has exact bias `(1 - qM) * (pM f - pR f)` | `PROVED` | Exact conditioning formula |
| `marginal_conditioning_distribution_unbiased_iff` | For `qM < 1`, the distribution conditional on marginal habitat equals the unconditional one iff form is independent of habitat (`∀ f, pM f = pR f`) | `PROVED` | Full-distribution independence iff |
| `marginal_bias_direction` | For `0 < qM < 1` and `0 ≤ sR < sM`, forms more frequent in marginal habitats are strictly over-represented and forms more frequent in productive habitats are strictly under-represented | `PROVED` | Sign of exact bias |
| `ethnographic_sample_matches_preservation_operator` | For a marginal-exclusive form (`pM f = 1, pR f = 0`), two-stratum sampling coincides with `PreservationOperator`, strictly overestimates the unconditional share when `sR < sM`, and is invariant to scaling sampling effort (`effort > 0`) | `BRIDGE` | Uses `Historiography.drowned_coast_preservation_bias`, `archive_bias_invariant_under_sampling_effort` |
| Recent ethnographic foragers were displaced disproportionately into marginal habitats by agricultural expansion, making the nomadic-egalitarian template a biased estimator of Late Pleistocene societies | Empirical historical-ethnographic template inference | `THESIS` | Singh & Glowacki (2022); selection lemma is `PROVED`, template inference is `THESIS` |

---

### 4. Egalitarianism as One Equilibrium (`Anthro.Pleistocene.EgalitarianEquilibrium`)

Two-stage sequential reverse-dominance game built on `Anthro.Power.ReverseDominance` (cf.
C. Boehm 1993, doi `10.1086/204166`; C. Boehm 1999, *Hierarchy in the Forest: The Evolution of
Egalitarian Behavior*, Harvard University Press, doi `10.4159/9780674028449`), bridged to
`Anthro.States.FlatPower` and `Unification.Engine.GameChoice`.

| Declaration | Statement in words | Label | Source / Note |
|---|---|---|---|
| `DominantBestResponse`, `IsSequentialEquilibrium`, `IsEgalitarianEq`, `IsHierarchicalEq`, `coexistenceParams` | Sequential equilibrium profiles `(tryDom, k)` of the aspiring dominant and `n` subordinates; egalitarian (`tryDom = false`) and unopposed hierarchical (`tryDom = true ∧ ¬ Winning`) equilibria; concrete witness `coexistenceParams` | `DEFINITION` | Built on `Anthro.Power.ReverseDominance` (cf. Boehm 1999) |
| `egalitarian_eq_iff` | With `E ≥ 0`, `e, c, G, P > 0`, `IsEgalitarianEq p G P k` iff `k = kmin E e`, `kmin E e ≤ n`, and `c ≤ g` (active coalition required; never `k = 0`) | `PROVED` | Uses `ReverseDominance.stable_winning_eq_kmin`, `stable_winning_iff` |
| `exists_egalitarian_eq_iff` | Under the same sign assumptions, an egalitarian equilibrium exists iff `kmin E e ≤ n` and `c ≤ g` | `PROVED` | Consequence of `egalitarian_eq_iff` |
| `hierarchical_eq_zero_of_kmin_ge_two` | Whenever `2 ≤ kmin E e` (`E ≥ 0`, `e > 0`, `c ≥ 0`, `G > 0`), `(true, 0)` is a hierarchical equilibrium | `PROVED` | Uses `ReverseDominance.empty_coalition_stable` |
| `coexistence_of_params` | Whenever `2 ≤ kmin E e ≤ n` and `c ≤ g` (`E ≥ 0`, `e, c, G, P > 0`), egalitarian `(false, kmin)` and hierarchical `(true, 0)` equilibria coexist for the exact same parameters | `PROVED` | Combines `egalitarian_eq_iff` and `hierarchical_eq_zero_of_kmin_ge_two` |
| `coexistence_witness` | For `coexistenceParams` (`E = 2, e = 1, n = 5, c = 1, g = 3`, `G = 2, P = 4`), `kmin = 3` and both `(false, 3)` and `(true, 0)` are sequential equilibria | `ILLUSTRATION` | Concrete instantiation of `coexistence_of_params` |
| `coexistence_iff_of_strict_gain` | When `c < g` (`E ≥ 0`, `e, c, G, P > 0`), egalitarian and hierarchical equilibria coexist iff `2 ≤ kmin E e ≤ n` | `PROVED` | Exact necessary and sufficient coexistence condition |
| `hierarchy_only_when_sanction_costly` | With `E ≥ 0` and `e, c, G, P > 0`, when `g < c`, no egalitarian equilibrium exists while `(true, 0)` remains a hierarchical equilibrium | `PROVED` | Breakdown of maintained egalitarianism under high sanctioning cost |
| `coexisting_equilibria_split_display_flatness` | In the coexistence region, for the same underlying display profile `d` (`∀ i, cap ≤ d i`, not already constant), measured displays are flat under the egalitarian equilibrium and non-flat under the coexisting hierarchical equilibrium | `PROVED` | Uses `Anthro.States.FlatPower.displays_flat_iff_responds` |
| `hierarchical_extraction_bounded_by_exit` | With `E ≥ 0`, `e > 0`, `c ≥ 0`, `G > 0`, `2 ≤ kmin E e`, `∑ i, payoff i ≤ S`, and `∀ i ≠ leader, outside i ≤ payoff i`, `(true, 0)` is a hierarchical equilibrium and the leader role's take is capped at `attainableExtraction leader S outside` | `PROVED` | Uses `Unification.Engine.GameChoice.exit_caps_leader_take` |
| Egalitarianism in historical forager societies was actively sustained by levelling norms (Boehm) rather than being a universal ancestral baseline (Singh & Glowacki) | Comparative anthropological claim | `THESIS` | Boehm (1999) (levelling norms); Singh & Glowacki (2022) (non-universality) |

---

## Where the Nomadic-Egalitarian Model Runs Counter to the Program's Ontology

The nomadic-egalitarian model — treating Late Pleistocene human life as universally organised into
small, mobile, egalitarian bands modelled on recent foragers — conflicts with this program's
ontology in four concrete ways:

1. **A single flat template for a high-dimensional space of social forms.** The model treats one
   low-dimensional equilibrium (mobile, low-storage, display-flat band) as the universal ancestral
   form. Even in our stripped-down ecological payoff model, no single form is optimal across valid
   environments (`EcologicalForms.no_single_optimal_form`), and even at a *fixed* parameter point
   where reverse dominance can sustain egalitarianism, a hierarchical equilibrium coexists
   (`EgalitarianEquilibrium.coexistence_of_params`). Moreover, flat dominance-display measurements
   do not imply flat underlying status or influence (`Anthro.Codes.MeasuredFlatness.hidden_chain`,
   `Anthro.States.FlatPower.influence_order_not_identifiable`,
   `SeasonalSnapshot.seasonal_census_reads_as_flat_over_strict_chain`).
2. **A snapshot read as a constant.** Treating a single-season ethnographic census or a single-
   season archaeological assemblage as a permanent social type confuses a low-dimensional temporal
   cut with the underlying seasonal menu. Under two-season alternation, a single-season census
   aliases the alternating population to a fixed type with probability equal to the matching
   season's weight (`SeasonalSnapshot.distinguishProb_alternating_vs_constant`,
   `Unification.Engine.GameChoice.single_season_record_underdetermines_menu`), and non-absorbing
   switching rules (`FortyTwo.GraeberWengrow.DawnOfEverything.switching_excludes_absorbing`)
   cannot be distinguished from fixed regimes from one season alone.
3. **Small groups treated as the natural unit.** Treating the ~25–50 person mobile band as the
   atomic natural unit of human sociality misses both the individual-agency level and nested
   multilevel organisation (`Unification.Anthro.Nested`, `Anthro.SocialStructure.FissionFusion`).
   Persons are the actors; group size is an outcome of ecological pulses, time budgets, storage,
   and coordination constraints (the group-size seasonality threshold is not in this revision).
   Reifying "the band" as a uniform ancestral actor violates person-level ontology.
4. **A biased ethnographic slice projected onto the whole.** Extrapolating from recent foragers —
   who survived predominantly in habitats unfavourable to agriculture — to all Late Pleistocene
   populations commits a non-random selection error whose exact magnitude is
   `Cov(ret, prob(·, f)) / E[ret]` (`SampleBias.selection_bias_eq_cov_div_mean`,
   `twoStratum_selection_bias_eq`). Collecting more ethnographies within the same biased habitat
   frame never removes that bias (`ethnographic_sample_matches_preservation_operator`).

---

## What the Nomadic-Egalitarian Model Gets Right

Rejecting the nomadic-egalitarian model as a *universal* Late Pleistocene template does not mean
the model is empty. Within its proper domain, it identifies three real structural facts that our
formalisation confirms:

1. **Mobile egalitarian bands are genuinely optimal in sparse, unpredictable habitats.** When
   resources are neither economically defendable nor profitable to store and seasonal pulses do
   not repay aggregation costs, mobile foraging strictly dominates both seasonal aggregation and
   sedentary storage (`EcologicalForms.not_defendable_and_no_storage_blocks_sedentism`,
   `mobileBand_strictlyOptimal_iff`).
2. **Reverse-dominance egalitarianism is a real, self-enforcing equilibrium.** When a coalition
   of `kmin ≤ n` subordinates can suppress an aspiring dominant at joining cost `c ≤ g`,
   deterring dominance is a genuine sequential equilibrium (`EgalitarianEquilibrium.egalitarian_eq_iff`)
   — not merely an ethnographic artefact.
3. **Mobility and exit options genuinely constrain extraction.** Even without a suppressing
   coalition, high non-leader outside options cap what any aspiring leader can extract
   (`Unification.Engine.GameChoice.exit_caps_leader_take`,
   `EgalitarianEquilibrium.hierarchical_extraction_bounded_by_exit`), and lowering non-leaders'
   exit outside options raises attainable extraction by `lostOutsideValue`
   (`EcologicalForms.enclosure_raises_extraction`).

The error of the nomadic-egalitarian model is therefore scope overgeneralisation — elevating one
ecologically contingent equilibrium and one biased ethnographic slice into a universal template
for the Late Pleistocene — rather than the internal logic of mobile egalitarian foraging itself.
