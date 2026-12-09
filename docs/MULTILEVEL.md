# Multilevel societies: the field's own hypotheses

Lean: `lean/Anthro/Multilevel/` (aggregator `Anthro.Multilevel`). Seven stated models of the
central hypotheses of the multilevel-society literature, each with its conclusion proved under
the premises listed. The models are stated for persons in a nested society. Every actor is an
individual person: a unit head, a woman, an unattached man (a bachelor), a disperser. Units,
bands, parties and tribes are cells of partitions of individuals, never agents.

The hypotheses come from studies of non-human primates, and so do the datasets named below;
they are cited as sources and as data sentences about those files, not as results of this
repository. A hypothesis here is a model whose conclusion is proved under stated premises.
Whether a model's premises hold in any human society is THESIS; each section states the
central hypotheses about primate multilevel societies, each with its conclusion proved under
the premises listed. Every actor is an individual animal: a leader male, a female, a bachelor,
a disperser. Units, bands, parties and tribes are cells of partitions of individuals, never
agents.

A hypothesis here is a model whose conclusion is proved under stated premises. Whether a
model's premises hold in any real primate population is THESIS; each section states the
comparative prediction the model implies and whether published datasets can test it.

Labels: PROVED (the Lean statement is the sentence), PROVED-WEAKER (what is missing is said),
BRIDGE (an existing theorem of this repository or a published result applied to the new
setting), CONDITIONAL (premises listed), DEFINITION, ILLUSTRATION, NAMED PREMISE, THESIS.

Every module imports and uses at least one module from another layer of the repository:
`Anthro.Power.ReverseDominance`, `Anthro.Family.PolygynyThreshold`, `Anthro.Foraging.IdealFree`,
`Anthro.Codes.Landau`, `Anthro.SocialStructure.FissionFusion`, `Anthro.Badge`,
`Anthro.Legibility.Segmentary`, `Anthro.Codes.MeasuredFlatness`, `Anthro.Codes.CodeSubstitution`,
and `Unification.Anthro.Nested` from the upstream `whole` package.

## Where this runs counter to the program's ontology

- **Scalar proxies for high-dimensional processes.** The takeover risk `ρ/k`, the seasonality
  index `σ`, the single fighting cost `κ`, and the four-cell Sterck classification each stand
  in for a many-dimensional process (who can reach whom, which resources are contested, how
  coalitions form). Each theorem is exact for the proxy and says nothing about what the proxy
  discards. A hand-set schedule such as `ρ/k` is a named premise, not a measurement.
- **Flat, one-shot payoffs.** Each leader or female compares a lone unit with one band of `k`
  units in a single decision. There are no repeated interactions, no coalitions beyond the
  additive-strength model, and no revision of the rules by the individuals themselves.
- **Units and bands are partitions, not agents.** This is the program's own stance and the
  models respect it: only individuals choose. What the models leave out is any account of how
  the partition itself is formed and re-formed by those choices.
- **Binary and ranked proxies for status.** Landau's `h`, and a four-way label for relationship
  style, compress status into one number or one of four bins; `measured_flat_band` shows the
  compression can hide a hierarchy.

What the source models get right: each states its premise, derives an exact threshold from it,
and makes a comparative prediction that can fail. The proofs here keep those thresholds exact
(the integer optimum, `s < n (1 - κ/q)`, `S < N (1 - β/q)`) and keep the premises named.

## Summary

| # | Hypothesis | Module | Key results | Label of the core result | Testable with published data? |
|---|---|---|---|---|---|
| 1 | Bachelor threat | `BachelorThreat` | `aggregation_gain_iff`, `optimal_band_size_iff`, `coalition_aggregation_iff` | CONDITIONAL on the takeover-risk schedule; PROVED within it | Not comparatively; one-population checks only |
| 2 | Infanticide avoidance, bodyguard | `Infanticide` | `bodyguard_threshold`, `female_prefers_band_iff`, `female_preference_mono_pressure` | CONDITIONAL; PROVED within it; BRIDGE to the polygyny threshold | Partly (proxy variables) |
| 3 | Socioecological model | `Socioecology` | `wgc_strong_iff`, `philopatry_favoured_iff`, `sterck_class_by_patch`, `despotic_landau_one` | CONDITIONAL; classification rule a NAMED PREMISE | No: patch size and dispersal not in the public files used here |
| 4 | Aggregation under predation and cold | `Aggregation` | `optimal_size_bracket`, `optimum_rises_with_seasonality`, `optimum_falls_with_seasonality`, `optimum_needs_tiers` | CONDITIONAL; "rises with seasonality" holds only if `P m ≤ h c₀` | Coarsely (group size against climate) |
| 5 | Fission–fusion | `PatchFission` | `fission_optimal_iff`, `fission_keeps_badge_favoured` | CONDITIONAL; PROVED within it | No |
| 6 | Chapais's deep structure | `DeepStructure` | `tribe_mono`, `tribeCount_antitone_rate`, `tribe_trivial_of_no_bonds`, `tribe_tier_strictly_coarser` | CONDITIONAL on recognition through the pair bond; PROVED-WEAKER for "the number of tribes falls weakly as the disperser set grows" | Partly, one species |
| 6 | Chapais's deep structure | `DeepStructure` | `tribe_mono`, `tribeCount_antitone_rate`, `tribe_trivial_of_no_bonds`, `tribe_tier_strictly_coarser` | CONDITIONAL on recognition through the pair bond; PROVED-WEAKER for "grows with the dispersal rate" | Partly, one species |
| 7 | Imports: hierarchy vs flat, measured flatness, codes for ties | `FlatVsTiered` | `tiered_exceeds_flat_cap`, `measured_flat_band`, `badge_reach_vs_ties` | PROVED (composition); BRIDGE | Not directly |

## 1. Bachelor threat (`BachelorThreat.lean`)

Leader males of `k` one-male units (OMUs) decide whether to form a band. Unit value `V`;
bachelor pressure `ρ`, the takeover probability of a lone unit; feeding cost `c` per other unit.

**NAMED PREMISE (Model A, the risk schedule).** In a band of `k` units the per-unit takeover
probability is `ρ / k`. **NAMED PREMISE (Model B).** Bachelor groups and leaders fight with
additive strength; the band keeps its units iff it wins.

| Declaration | Statement | Label |
|---|---|---|
| `dilutionCost`, `IsOptimal`, `optSize` | `B/k + c k`; `k ≥ 1` minimises it over all sizes `m ≥ 1`; least `k ≥ 1` with `R ≤ k (k+1)` | DEFINITION |
| `dilutionCost_sub` | `f m - f k = (m - k)(c m k - B)/(m k)` | PROVED |
| `isOptimal_iff` | For `B, c ≥ 0`, `k ≥ 1` is optimal iff `c (k-1) k ≤ B ≤ c k (k+1)` | PROVED |
| `optSize_isOptimal`, `optSize_mono` | For `B ≥ 0`, `c > 0`: `optSize (B/c)` is optimal; `optSize` is monotone | PROVED |
| `leaderPayoff` | `V (1 - ρ/k) - c (k-1)` | DEFINITION |
| `aggregation_gain_iff_general` | For any risk schedule `r`: band beats solitude iff `c (k-1) < V (r 1 - r k)` | DEFINITION (the verbal hypothesis restated) |
| `aggregation_gain_iff` | For `k ≥ 2`: band of `k` beats solitude iff `c k < V ρ` | PROVED (under Model A) |
| `optimal_band_size_iff` | For `V ρ ≥ 0`, `c > 0`, `k ≥ 1`: `k` maximises the leader's payoff iff `c (k-1) k ≤ V ρ ≤ c k (k+1)` (if `c < 0` the payoff is unbounded above in `k`) | PROVED (under Model A) |
| `optSize_isOptimal`, `optSize_mono` | `optSize (B/c)` is optimal; `optSize` is monotone | PROVED |
| `leaderPayoff` | `V (1 - ρ/k) - c (k-1)` | DEFINITION |
| `aggregation_gain_iff_general` | For any risk schedule `r`: band beats solitude iff `c (k-1) < V (r 1 - r k)` | DEFINITION (the verbal hypothesis restated) |
| `aggregation_gain_iff` | For `k ≥ 2`: band of `k` beats solitude iff `c k < V ρ` | PROVED (under Model A) |
| `optimal_band_size_iff` | `k` maximises the leader's payoff iff `c (k-1) k ≤ V ρ ≤ c k (k+1)` | PROVED (under Model A) |
| `optimal_band_size` | `optSize (V ρ / c)` attains the maximum | PROVED |
| `optimal_band_size_mono_pressure`, `optimal_band_size_antitone_cost` | Optimal size rises weakly with `ρ`, falls weakly with `c` | PROVED |
| `coalitionPayoff` | Keep the unit iff `ReverseDominance.Winning E e k` | DEFINITION |
| `coalition_aggregation_iff` | If a lone leader loses (`e ≤ E`), band of `k ≥ 1` beats solitude iff `kmin E e ≤ k` and `c (k-1) < V` | PROVED (under Model B; uses `ReverseDominance.additive_winning_iff`) |
| `coalition_optimal_size` | For `E ≥ 0`, `e > 0`, `c ≥ 0`: if `c (kmin - 1) < V`, `kmin E e` is an optimal band size | PROVED |
| `coalition_optimal_size` | If `c (kmin - 1) < V`, `kmin E e` is an optimal band size | PROVED |
| `kmin_mono_bachelor_strength` | The minimal protective band grows weakly with bachelor strength | PROVED |

The optimum is proved for integer band sizes; the continuous approximation `√(Vρ/c)` is not
claimed.

**Prediction.** Across populations or species with one-male units, the number of units per
band rises with bachelor pressure (bachelors per leader male, or takeover rate) and falls with
feeding competition (food patch size relative to unit size, or day-range cost). Under Model B,
the minimal band size steps up with the size of bachelor groups.

**Data.** Not testable comparatively with the files used here. The gelada association data of
Snyder-Mackler et al. (2014; Dryad doi 10.5061/dryad.d8p5g; *Molecular Ecology* 23:6179–6191,
doi 10.1111/mec.12987) record unit and band membership including bachelors for three bands of
one population: enough to describe, not to estimate a slope. A test needs band size, bachelor
counts and a feeding-competition measure across many populations.

## 2. Infanticide avoidance and the bodyguard hypothesis (`Infanticide.lean`)

A woman values her infant's survival at `W`; her unit is taken over with probability `ρ / k`
A female values her infant's survival at `W`; her unit is taken over with probability `ρ / k`
(Model A); a takeover kills her infant with probability `ι`; each other unit costs her `cf`.

| Declaration | Statement | Label |
|---|---|---|
| `maleGain` | Incoming male's gain `g (T - delay)` | DEFINITION |
| `infanticide_favoured_iff` | Killing (cost `κ`) pays iff `κ < g (L - d)`: the lactational delay saved, valued at `g` | PROVED (a rearrangement of the stated model) |
| `femalePayoff`, `femalePayoff_eq` | `W (1 - ι ρ / k) - cf (k-1)`; it is Model A with value `W` and pressure `ι ρ` | DEFINITION (`femalePayoff_eq` holds by `rfl`) |
| `bodyguard_threshold` | She prefers the band iff `cf (k-1)/W < ι ρ (1 - 1/k)`: the polygyny threshold with infant survival as the resource | BRIDGE (`Anthro.Family.PolygynyThreshold.polygyny_threshold_linear`) |
| `female_prefers_band_iff` | For `k ≥ 2`: she prefers the band iff `cf k < W ι ρ` | PROVED |
| `female_preference_mono_pressure` | A preference for a band at pressure `ρ` holds at any `ρ' ≥ ρ` | PROVED |
| `female_optimal_band_mono_pressure` | Her optimal band size rises weakly with `ρ` | PROVED |
| `female_wants_larger_bands` | For `c, cf > 0`, `ρ ≥ 0`: if `V/c ≤ W ι / cf`, every band of `k ≥ 2` units that the leader strictly prefers to solitude she strictly prefers too | PROVED |

**Prediction.** Where males commit infanticide after takeovers (`ι > 0`) and takeover pressure
is high, females associate with units inside larger bands; female preference for bands rises
with bachelor pressure (`female_preference_mono_pressure`) and her optimal band size rises
weakly with it (`female_optimal_band_mono_pressure`). Where `V/c ≤ W ι / cf` every band the
leader prefers to solitude she prefers too (`female_wants_larger_bands`); this is an inclusion
of preferred bands, and does not say her optimal band is larger than his.
| `female_wants_larger_bands` | If `V/c ≤ W ι / cf`, every band the leader prefers to solitude she prefers too | PROVED |

**Prediction.** Where males commit infanticide after takeovers (`ι > 0`) and takeover pressure
is high, females associate with units inside larger bands; female preference for bands rises
with bachelor pressure, and where `W ι / cf > V / c` females favour larger bands than leaders
do (a sexual conflict over band size).

**Data.** Partly. Lukas & Clutton-Brock (2014, *PNAS*, doi 10.1073/pnas.1401012111; data Dryad
doi 10.5061/dryad.hc967) code male infanticide, home-range overlap and social system across
primates: the association between infanticide and range overlap (a proxy for aggregation) can
be tested; band size and bachelor pressure are not in those files. Lukas & Huchard (2014,
*Science*) give a mammal-wide infanticide coding.

## 3. The socioecological model (`Socioecology.lean`)

A group of `n` females at a patch of `s` feeding sites of quality `q`; fighting cost `κ`;
defendable resource `QB` with defendability `δ`, participation cost `κB`; relatedness `r`;
dispersal benefit `D`.

**NAMED PREMISES.** (i) A top-ranked female who wins contests always feeds, so her gain over
the scramble share is `q max 0 (1 - s/n)`. (ii) A philopatric female's benefit is kin support
worth `r (contestGain + bgcGain)` against a dispersal benefit `D`. (iii) The Sterck et al.
(1997) classification: strong WGC gives a nepotistic class, strong BGC a resident class (and
with WGC a tolerant one), neither gives dispersal-egalitarian.

| Declaration | Statement | Label |
|---|---|---|
| `contestGain`, `bgcGain`, `philopatryAdvantage` | The three payoffs above | DEFINITION |
| `scramble_share_eq` | Scramble share `q min(s,n)/n = q - contestGain` | PROVED |
| `contestGain_pos_iff` | A rank advantage exists iff `s < n` | PROVED |
| `wgc_strong_iff` | Contest pays iff `s < n (1 - κ/q)` | PROVED (under premise i) |
| `contestGain_antitone_patch`, `contestGain_mono_group` | WGC weakens with patch size, strengthens with group size | PROVED |
| `scramble_equal_intake` | Under the ideal free distribution every female's intake is equal | BRIDGE (`Anthro.Foraging.IdealFree.inputMatching_equal_intake`) |
| `bgc_strong_iff` | BGC pays iff `n κB < δ QB` | PROVED (a rearrangement) |
| `philopatry_favoured_iff` | Without BGC, philopatry is favoured iff `s < n (1 - D/(r q))` | PROVED (under premise ii) |
| `abilityTournament`, `despotic_landau_one` | Contests settled by a fixed ranking of ability give Landau's `h = 1` | DEFINITION; BRIDGE (`Anthro.Codes.Landau.Tournament.landau_eq_one_iff`) |
| `SterckClass`, `classify`, `groupClass` | The four categories and the rule | DEFINITION; NAMED PREMISE (iii) |
| `sterck_class_by_patch` | A group is resident-nepotistic (with or without tolerance) iff `s < n (1 - κ/q)` | PROVED (under premises i and iii) |

**Prediction.** Across populations, within-group contest, and with it the resident-nepotistic
classes of the named rule (`sterck_class_by_patch`), occur where usable food patches are smaller
than the foraging group by a margin set by fighting cost (`s < n (1 - κ/q)`); scramble and
dispersal where patches are large relative to the group. Larger groups on the same food shift
toward contest. Coalitions are not in the model, and the model does not derive a linear
hierarchy from small patches: `despotic_landau_one` is the separate statement that contests
settled by a fixed ability ranking give `h = 1` exactly, with no patch hypothesis.
**Prediction.** Across primate populations, female philopatry, nepotistic coalitions and a
linear dominance hierarchy (Landau's `h` near 1) occur where usable food patches are smaller
than the foraging group by a margin set by fighting cost; dispersal and egalitarian relations
where patches are large relative to the group. Larger groups on the same food shift toward
contest.

**Data.** Not with the public files used here: none records patch size together with group
size and female dispersal. The primate group-size and range compilation (figshare doi
10.6084/m9.figshare.27214590) has group size and home range only.

## 4. Aggregation under predation and cold or seasonal scarcity (`Aggregation.lean`)

An individual in a band of `k` pays predation risk `P/k`, heat loss `σ h / k` and foraging cost
`(c₀ + σ m) k`, with `σ` the severity of the cold or lean season.

| Declaration | Statement | Label |
|---|---|---|
| `bandCost` | `dilutionCost (P + σh) (c₀ + σm)` | DEFINITION |
| `optimal_size_bracket` | `k` optimal iff `(c₀+σm)(k-1)k ≤ P+σh ≤ (c₀+σm) k (k+1)` | PROVED (under the stated model; reuses `BachelorThreat.isOptimal_iff`) |
| `optimal_size_attained` | `optSize ((P+σh)/(c₀+σm))` is optimal | PROVED |
| `ratio_mono_iff` | For `σ < σ'`, the benefit-to-cost ratio is weakly higher at `σ'` iff `P m ≤ h c₀` | PROVED |
| `optimum_rises_with_seasonality` | If `P m ≤ h c₀` the optimal band size rises weakly with `σ` | PROVED |
| `optimum_falls_with_seasonality` | If `h c₀ ≤ P m` it falls weakly with `σ` | PROVED |
| `optimum_needs_tiers` | If the optimum `N` exceeds `maxGroupSize T τ`, no cohesive group of `N` is sustainable, and `N` can be held in `m` sustainable units iff `N ≤ m · maxGroupSize T τ` | PROVED (uses `Unification.Anthro.SocialStructure.fission_iff`) |

"The optimum rises with seasonality" is therefore not a general consequence of the model. It
holds when the cold-season benefit of aggregation grows faster, relative to the baseline
predation benefit, than the cold-season foraging cost grows relative to its baseline.

**Prediction.** Band size is larger in colder and more seasonal habitats where foraging costs
do not rise steeply in the lean season (for example, where fallback foods are dense), and
smaller where scarcity dominates. When the optimum exceeds the size of a cohesive group, the
band is organised in units.

**Data.** Coarsely. PanTHERIA (Jones et al. 2009, *Ecology* 90:2648, doi 10.1890/08-1494.1)
gives social group size with species-level climate variables; that permits a test of the sign
of the group-size–seasonality slope, but it cannot separate the huddling benefit `h` from the
scarcity cost `m`, so the model predicts no single sign without further data.

## 5. Fission–fusion (`PatchFission.lean`)

A band of `N` either forages together at a patch of `S` sites (scramble share plus cohesion
benefit `β`), or splits into parties of at most `S` at separate patches.

| Declaration | Statement | Label |
|---|---|---|
| `togetherPayoff` | `q min(S,N)/N + β` | DEFINITION |
| `fission_optimal_iff` | Fission is strictly better iff `S < N (1 - β/q)` | PROVED (under the stated model; reuses `Socioecology.wgc_strong_iff`) |
| `fission_threshold_mono_band` | For `0 < q` and `β ≤ q`, the threshold patch size rises with band size (for `β > q` it is negative and falls) | PROVED |
| `fission_threshold_mono_band` | The threshold patch size rises with band size | PROVED |
| `fissionSociety` | Individuals, parties, band as a `Unification.Anthro.Nested.MultilevelSociety` | DEFINITION |
| `fissionSociety_overlap_antitone` | Out-of-cell encounter probability falls weakly from individuals to parties to band | PROVED (`Unification.Anthro.Badge.tier_overlap_antitone`) |
| `fission_raises_overlap` | Splitting into finer parties weakly raises out-of-cell encounters | PROVED (`Unification.Anthro.Badge.overlap_antitone_refinement`) |
| `fission_keeps_badge_favoured` | If a reliable badge pays at the coarser partition, a reliable badge at the finer one pays at the same cost | PROVED (`Unification.Anthro.Badge.reliable_badge_favoured_iff`) |

The same threshold form appears in sections 3 and 5: the scramble shortfall `contestGain` is
both what a dominant female gains by contest and what a cohesive band loses by staying
together.

**Prediction.** Party size tracks patch size: bands split when usable patches fall below a
size proportional to band size, and the threshold patch size is larger for larger bands.
Species with stronger cohesion benefits (higher predation) split at smaller patches.

**Data.** Not with the public files used here: a test needs party sizes recorded with patch
sizes.

## 6. Chapais's deep structure (`DeepStructure.lean`)

Individuals with natal and residence groups, partners (an arbitrary `spouse` map) and pair-bond flags; `D` the dispersers.
Individuals with natal and residence groups, partners and pair bonds; `D` the dispersers.

**NAMED PREMISE (recognition through the bond).** A disperser keeps recognised ties between
groups only if pair-bonded: a bonded disperser links its natal and residence groups (kin) and
its natal group to its partner's (affinity).

| Declaration | Statement | Label |
|---|---|---|
| `Population`, `Link`, `tribe` | The model; direct links; the equivalence relation they generate | DEFINITION |
| `tribe_mono` | More dispersers give a weakly coarser tribe relation | PROVED |
| `linkCount`, `linkCount_mono` | Bonded dispersers counted; monotone in `D` | DEFINITION; PROVED |
| `tribeCount`, `tribeCount_antitone` | Number of tribes; antitone in `D` | DEFINITION; PROVED |
| `tribeCount_antitone_rate` | For a dispersal schedule of sets monotone in a rate, the number of tribes falls weakly as the rate rises | PROVED-WEAKER (monotone sets, not expected counts under a random process) |
| `tribe_trivial_of_no_bonds`, `tribeCount_no_bonds` | Without pair bonds every group is its own tribe | PROVED |
| `tribe_trivial_of_no_dispersal` | Without dispersal every group is its own tribe | PROVED |
| `bonded_disperser_links`, `bonded_disperser_affinal` | A bonded disperser joins natal and residence groups, and its natal group and its `spouse`'s natal group, in one tribe. `spouse` is an arbitrary map: no mutual bond is assumed, so the second statement is about the `spouse` map, not a proved pair bond | PROVED |
| `tribeCount_antitone_rate` | For a dispersal schedule monotone in a rate, the number of tribes falls weakly as the rate rises | PROVED-WEAKER (monotone sets, not expected counts under a random process) |
| `tribe_trivial_of_no_bonds`, `tribeCount_no_bonds` | Without pair bonds every group is its own tribe | PROVED |
| `tribe_trivial_of_no_dispersal` | Without dispersal every group is its own tribe | PROVED |
| `bonded_disperser_links`, `bonded_disperser_affinal` | A bonded disperser joins natal and residence groups, and natal groups of the pair, in one tribe | PROVED |
| `levelRel`, `deepStructure` | Individuals, groups, tribes, population as a four-level `Unification.Anthro.Nested.MultilevelSociety` | DEFINITION |
| `tribe_tier_strictly_coarser` | With a bonded disperser between two inhabited groups, the tribe level merges groups the group level separates | PROVED |

The model is indifferent to which sex disperses. Chapais's own argument, that pair bonds make
paternal kin and in-laws recognisable, is the named premise, not a result.

**Prediction.** Between-group kin and affinal ties, and a higher tier of groups linked by them,
are found where pair bonds are stable and dispersal is common; neither pair bonds without
dispersal nor dispersal without stable bonds produces the tier.

**Data.** Not a test of this model. The gelada data (Dryad doi 10.5061/dryad.d8p5g) record
association between unit pairs by tier (band, team, community), and the associated paper
relates female relatedness to these tiers; whether the deposit itself holds the relatedness
matrix is [verify]. Gelada units are polygynous, females are philopatric and males disperse
(Snyder-Mackler et al. 2014, doi 10.1111/mec.12987 [verify: wording]), so
female relatedness by tier is not an affinal tie through a pair bond, and the deposit records
neither pair bonds nor affinal links. The proved claim (a bonded disperser merges its natal and
residence groups) is not what these data measure. A test would need pair-bond and dispersal
codings with between-group kin and affinal ties.
**Data.** Partly, within one species. The gelada data (Dryad doi 10.5061/dryad.d8p5g) give
association between unit pairs by tier (band, team, community), and the associated paper
relates female relatedness to these tiers; whether the deposit itself holds the relatedness
matrix is [verify]. Comparative pair-bond and dispersal codings would be needed across species.

## 7. Results reused from other layers (`FlatVsTiered.lean`)

| Declaration | Statement | Label |
|---|---|---|
| `tiered_exceeds_flat_cap` | With `maxGroupSize T τ = b ≥ 2` and depth `D ≥ 2`, the uniform nested society has sustainable base units of `b` and a top unit of `b^D` that is not sustainable as a flat group | PROVED (composes `sustainable_iff_card_le` and `Segmentary.card_uniform_group`) |
| `measured_flat_band` | A dominance measure that ignores a status dimension cannot distinguish a fully tied band from a strict hierarchy | BRIDGE (restates `Anthro.Codes.MeasuredFlatness.flat_vs_chain`; no new proof) |
| `badge_reach_vs_ties` | Ties only: reach at most `⌊T/τ⌋`; one category code: reach unbounded in category size | BRIDGE (conjunction of `Anthro.Codes.CodeSubstitution.ties_only_bounded` and `reach_unbounded`; no new proof) |

The general hierarchy-versus-flat group-size scaling law is being developed on the `scaling`
branch, and kinship-algebra results on the `kinship` branch; neither is on `main`, and nothing
here depends on them.

**Prediction.** Societies larger than the largest cohesive group are nested; an egalitarian
reading on one dominance measure is not evidence of an egalitarian society; individuals in
large bands recognise others by category markers more than by individual relationships.

**Data.** The between-group signalling data of Grueter and Lüpold (2024; Dryad doi
10.5061/dryad.1g1jwsv5g) relate ornamentation to home-range overlap across primates. They do
not test the badge threshold in section 5. In that dataset, multilevel species carry a default
100% overlap between core units, because overlap was scored at a different tier for them. Any
apparent threshold near full overlap therefore marks that coding rule. A test would need
overlap scored at the same tier for every species.
**Data.** The between-group signalling data (Dryad doi 10.5061/dryad.1g1jwsv5g; Grueter &
Lüpold 2024) relate ornamentation to home-range overlap across primates, which bears on the
badge threshold used in section 5, not directly on the three statements here.

## Sources

Field overviews:

- C. C. Grueter, B. Chapais, D. Zinner (2012), "Evolution of multilevel social systems in
  nonhuman primates and humans", *International Journal of Primatology* 33:1002–1037,
  doi 10.1007/s10764-012-9618-z.
- C. C. Grueter, X. Qi, B. Li, M. Li (2017), "Multilevel societies", *Current Biology*
  27:R984–R986, doi 10.1016/j.cub.2017.06.063.
- C. C. Grueter, X. Qi, D. Zinner, T. Bergman, M. Li, Z. Xiang, et al. (2020), "Multilevel
  organisation of animal sociality", *Trends in Ecology & Evolution* 35:834–847,
  doi 10.1016/j.tree.2020.05.003.
- L. Swedell, T. Plummer (2012), "A papionin multilevel society as a model for hominin social
  evolution", *International Journal of Primatology* 33:1165–1193,
  doi 10.1007/s10764-012-9600-9.

Bachelor threat and male cooperation:

- X. Qi, P. Garber, W. Ji, Z. Huang, K. Huang, P. Zhang, et al. (2014), "Satellite
  telemetry and social modeling offer new insights into the origin of primate multilevel
  societies", *Nature Communications* 5:5296, doi 10.1038/ncomms6296.
- X. Qi, K. Huang, G. Fang, C. C. Grueter, D. Dunn, Y. Li, et al. (2017), "Male
  cooperation for breeding opportunities contributes to the evolution of multilevel
  societies", *Proceedings of the Royal Society B* 284:20171480, doi 10.1098/rspb.2017.1480.
- C. C. Grueter, C. P. van Schaik (2010), "Evolutionary determinants of modular societies in
  colobines", *Behavioral Ecology* 21:63–71, doi 10.1093/beheco/arp149.

Infanticide and the bodyguard hypothesis:

- S. B. Hrdy (1974), "Male–male competition and infanticide among the langurs (*Presbytis
  entellus*) of Abu, Rajasthan", *Folia Primatologica* 22:19–58, doi 10.1159/000155616.
- S. B. Hrdy (1979), "Infanticide among animals: a review, classification, and examination of
  the implications for the reproductive strategies of females", *Ethology and Sociobiology*
  1:13–40, doi 10.1016/0162-3095(79)90004-9.
- R. W. Wrangham (1979), "On the evolution of ape social systems", *Social Science
  Information* 18:336–368, doi 10.1177/053901847901800301.
- C. P. van Schaik, P. M. Kappeler (1997), "Infanticide risk and the evolution of male–female
  association in primates", *Proceedings of the Royal Society B* 264:1687–1694,
  doi 10.1098/rspb.1997.0234.
- D. Lukas, E. Huchard (2014), "The evolution of infanticide by males in mammalian societies",
  *Science* 346:841–844, doi 10.1126/science.1257226.

Socioecological model:

- R. W. Wrangham (1980), "An ecological model of female-bonded primate groups", *Behaviour*
  75:262–300, doi 10.1163/156853980X00447.
- C. P. van Schaik (1989), "The ecology of social relationships amongst female primates", in
  V. Standen, R. A. Foley (eds.), *Comparative Socioecology*, Oxford: Blackwell, pp. 195–218
  [verify].
- L. A. Isbell (1991), "Contest and scramble competition: patterns of female aggression and
  ranging behavior among primates", *Behavioral Ecology* 2:143–155, doi 10.1093/beheco/2.2.143.
- E. H. M. Sterck, D. P. Watts, C. P. van Schaik (1997), "The evolution of female social
  relationships in nonhuman primates", *Behavioral Ecology and Sociobiology* 41:291–309,
  doi 10.1007/s002650050390.

Aggregation and fission–fusion:

- W. D. Hamilton (1971), "Geometry for the selfish herd", *Journal of Theoretical Biology*
  31:295–311, doi 10.1016/0022-5193(71)90189-5.
- C. P. van Schaik (1983), "Why are diurnal primates living in groups?", *Behaviour*
  87:120–144, doi 10.1163/156853983X00147.
- F. Aureli, C. Schaffner, C. Boesch, S. Bearder, J. Call, C. Chapman, et al. (2008),
  "Fission–fusion dynamics", *Current Anthropology* 49:627–654, doi 10.1086/586708.

Deep structure:

- B. Chapais (2008), *Primeval Kinship: How Pair-Bonding Gave Birth to Human Society*,
  Cambridge, MA: Harvard University Press, doi 10.4159/9780674029422.
- B. Chapais (2011), "The deep social structure of humankind", *Science* 331:1276–1277,
  doi 10.1126/science.1203281.

Badges and between-group signalling:

- C. C. Grueter, K. Isler, B. Dixson (2015), "Are badges of status adaptive in large
  complex primate groups?", *Evolution and Human Behavior* 36:398–406,
  doi 10.1016/j.evolhumbehav.2015.03.003.
- C. C. Grueter, S. Lüpold (2024), "The role of between-group signaling in the evolution of
  primate ornamentation", *Evolution Letters* 8:927–935, doi 10.1093/evlett/qrae045.

Every DOI above was resolved on Crossref (titles, years, volumes and pages checked against the
record). The van Schaik (1989) chapter has no DOI and is marked [verify]; the Chapais (2008)
subtitle is not in the Crossref record and is [verify].
