# Social structure of human societies in Lean 4

Lean library: [`lean/Anthro/SocialStructure/`](../lean/Anthro/SocialStructure/), aggregator
[`lean/Anthro/SocialStructure.lean`](../lean/Anthro/SocialStructure.lean). Namespace
`Unification.Anthro.SocialStructure` (the structural-demographic model sits in
`Unification.Anthro.SocialStructure.StructuralDemographic`). Build one module with
`cd lean && lake build Anthro.SocialStructure`.

Every module ends with an axiom audit: each declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom
axioms.

Scope: human societies only. Individuals are the agents throughout. A unit, a group or a state
is a set of individuals, or a ledger they keep, and never acts on its own.

## Status legend

* **PROVED**: the Lean statement is the claim in the row.
* **PROVED-WEAKER**: a Lean theorem proves part of the claim; the row says what is missing.
* **CONDITIONAL**: proved under named premises listed in the row.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **BRIDGE**: a classical result, re-proved in Lean in the exact model stated, or an upstream
  result used as given; the source is given.
* **BRIDGE**: the Lean statement is a classical result, stated faithfully, re-proved here or
  taken from upstream, with its source. A model-specific corollary in the spirit of a
  published result is **PROVED**, with "cf." the source.
* **THESIS**: a claim that the mathematics here does not prove.

Model hypotheses that appear as theorem arguments (for example `0 < r ≤ 1`, or the fitness
model being linear) are listed with the claim; they are part of the statement, not hidden
premises.

---

## 1. Nested partitions (`NestedLayers.lean`)

A multilevel society is a chain of coarsening partitions of a finite set of individuals,
`⊥ = level 0 ≤ … ≤ level k = ⊤` (upstream `Unification.Anthro.Nested.MultilevelSociety`).

| Claim | Declaration | Status |
|---|---|---|
| A multilevel society is a monotone chain of partitions from singletons to the whole population; mean unit size; mean ratio between adjacent levels | `Unification.Anthro.Nested.MultilevelSociety`, `meanLayerSize`, `scalingRatio` (upstream `nine-fourths`) | DEFINITION |
| The scaling ratio is the branching factor, and the product of ratios is `N` | `scalingRatio_eq_branching_factor`, `prod_scalingRatio_eq_card` (upstream `nine-fourths`) | BRIDGE |
| For `l ≤ m ≤ k`, level `l` refines level `m` | `level_le_of_le` | PROVED |
| The number of units never increases going up | `unitCount_antitone` | PROVED |
| An individual's lower-level unit lies inside its higher-level unit | `part_subset_of_le` | PROVED |
| Child units of a unit; their number | `children`, `childCount` | DEFINITION |
| A unit's size is the sum of its child units' sizes | `card_eq_sum_children` | PROVED |
| Units of a level are counted by their parents | `unitCount_eq_sum_childCount` | PROVED |
| If no unit has more than `b` child units, every level-`l` unit has at most `b^l` members | `card_part_le_pow_of_branching` | PROVED |
| Under that branching bound, `N ≤ b^k` | `card_le_pow_of_branching` | PROVED |
| Under that branching bound with `b ≥ 2`, the number of levels is at least `log N / log b` | `depth_ge_log_of_branching` | PROVED |
| Mean ratios all `≤ r` give `N ≤ r^k`; all `≥ r ≥ 0` give `r^k ≤ N` | `card_le_pow_of_scalingRatio_le`, `pow_le_card_of_le_scalingRatio` | PROVED |
| Mean ratios all `≤ r` (with `r > 1`) force `k ≥ log N / log r`; all `≥ r > 1` force `k ≤ log N / log r` | `depth_ge_log_of_scalingRatio_le`, `depth_le_log_of_le_scalingRatio` | PROVED |

## 2. Layer ratios 3 and 4 (`LayerRatios.lean`)

Two estimates are kept apart:

* W.-X. Zhou, D. Sornette, R. A. Hill, R. I. M. Dunbar (2005), *Discrete hierarchical
  organization of social group sizes*, Proc. R. Soc. B **272**(1561), 439–444,
  doi `10.1098/rspb.2004.2970`: a "preferred scaling ratio close to three".
* M. J. Hamilton, B. T. Milne, R. S. Walker, O. Burger, J. H. Brown (2007), *The complex
  structure of hunter–gatherer social networks*, Proc. R. Soc. B **274**(1622), 2195–2203,
  doi `10.1098/rspb.2007.0564`: a branching ratio close to 4 across 339 hunter-gatherer
  societies.

"Ratio" in the Lean is the mean-size ratio of adjacent levels (equal to the mean number of
child units per parent), not exact branching of every unit. Whether the two papers measure the
same quantity is not asserted. No claim is made that either dataset fits a constant-ratio
model; that is a lead, not a finding.

| Claim | Declaration | Status |
|---|---|---|
| A constant mean ratio `r` gives mean layer sizes `r^l` | `meanLayerSize_eq_pow_of_const_ratio` | PROVED |
| A constant mean ratio `r` over `k` levels forces `N = r^k` | `card_eq_pow_of_const_ratio` | PROVED |
| A constant mean ratio `r > 1` forces exactly `k = log N / log r` levels | `depth_eq_log_div_log_of_const_ratio` | PROVED |
| Size and depth force the ratio: two constant-ratio chains of the same depth `k ≥ 1` on one population have the same ratio | `const_ratio_unique` | PROVED |
| Exact constant ratios `r₁`, `r₂` that are coprime naturals cannot both hold on a population of more than one individual, at any depths | `exact_coprime_ratios_force_singleton` | PROVED |
| No population of more than one individual carries both an exact constant ratio 3 chain and an exact constant ratio 4 chain | `no_population_has_exact_ratio_three_and_four` | PROVED |
| Predicted depth `log N / log r`; predicted layer size `c · r^l` | `predictedDepth`, `predictedSize` | DEFINITION |
| At the same `N`, the depth gap is `log N · (1/log 3 − 1/log 4)` (unfolding of the definition) | `predictedDepth_three_sub_four` | ILLUSTRATION |
| For every `N > 1`, ratio 4 predicts strictly fewer levels than ratio 3 | `predictedDepth_four_lt_three` | PROVED |
| The ratio of predicted depths is `log 4 / log 3`, independent of `N` | `predictedDepth_ratio_three_four` | PROVED |
| The depth gap grows strictly with `N` | `predictedDepth_gap_strictMono` | PROVED |
| With the same innermost unit size, layer `l` is `(4/3)^l` times larger under ratio 4 (unfolding of the definition) | `predictedSize_ratio_four_three` | ILLUSTRATION |
| For `r > 1`, `predictedDepth r N` is the depth of every constant-ratio-`r` society of size `N` | `depth_eq_predictedDepth` | PROVED |
| On one population with `N > 1`, a chain with all mean ratios `≤ 3` has strictly more levels than a chain with all mean ratios `≥ 4` | `depth_ratio_le_three_gt_depth_ratio_ge_four` | PROVED |
| Two-level society (individuals, then everyone); its only ratio is `N` | `twoLevel` (DEFINITION), `scalingRatio_twoLevel` | PROVED |
| The constant-ratio hypotheses are satisfiable: exact ratio 3 on three individuals, exact ratio 4 on four, depth one | `exact_ratio_witnesses` | ILLUSTRATION |
| Least whole number of levels with `N ≤ r^k` | `minDepth` (`Nat.clog r N`), `minDepth_spec` | DEFINITION / PROVED (spec) |
| Ratio 4 never needs more whole levels than ratio 3 | `minDepth_four_le_three` | PROVED |
| At `N = 150`: ratio 3 needs 5 whole levels, ratio 4 needs 4 | `minDepth_example_150` | ILLUSTRATION |
| A constant ratio explains the observed groupings | — | THESIS (not claimed; a lead to test) |

Upstream `Unification.Anthro.Nested` separately shows that a per-path coordination-cost model
is minimised at `e` (integer optimum 3), and that the optimum moves under other cost models
(BRIDGE; not re-proved here).

## 3. Multilevel selection with between-group competition (`GroupCompetition.lean`)

Model (DEFINITION, `competitionFitness`): `w i = w₀ − c · z i + β · (Z_{grp i} − z̄)`, with `c`
the individual cost of the cooperative trait and `β` the strength of linear zero-sum
competition between groups (the slope of an individual's fitness on its group's mean trait;
group-mean fitness has slope `β − c`). Transmission is faithful (`z' = z`). Group payoffs of
any shape, including contest functions and non-zero-sum payoffs, are covered in section 8. Background: S. Bowles (2006), *Group Competition, Reproductive
Leveling, and the Evolution of Human Altruism*, Science **314**(5805), 1569–1572,
doi `10.1126/science.1134829` (argument and estimates; not reproduced).

| Claim | Declaration | Status |
|---|---|---|
| Exact two-level Price identity (Price 1972, Ann. Hum. Genet. **35**(4), 485–490) | `Unification.Anthro.Price.multilevel_price_expanded` (upstream) | BRIDGE |
| Linear public-goods fitness model: `w̄Δz̄ = b·Var_G(Z) − c·Var(z)` | `Unification.Anthro.Price.linear_public_goods_price` (upstream) | BRIDGE |
| Law of total variance (the usual within/between variance split) | `Unification.Anthro.Price.law_of_total_variance` (upstream) | BRIDGE |
| The population average of each individual's group mean is the population mean | `wMean_groupMean_comp` | PROVED |
| The competition term averages to zero (zero-sum) | `competition_zero_sum` | PROVED |
| Mean fitness is `w₀ − c·z̄`, independent of `β` | `competition_mean_fitness` | PROVED |
| Within each group of nonzero weight, `W_g·ΔZ_g = −c·Var_g(z)` | `within_group_change_eq` | PROVED |
| With `c ≥ 0`, `W_g·ΔZ_g ≤ 0` in every group of nonzero weight; `< 0` when also `c > 0` and the group varies | `within_group_decline`, `within_group_strict_decline` | PROVED |
| With `c > 0`, internal variation and positive group-mean fitness `W_g`, the offspring mean trait in the group, `E_g[w·z]/W_g`, is strictly below `Z_g` | `within_group_mean_declines` | PROVED |
| With `w̄ ≠ 0`, `w̄·Δz̄ = β·Var_G(Z) − c·Var(z)` (upstream `linear_public_goods_price` with intercept `w₀ − β·z̄`; new here only through the zero-sum rows above) | `competition_price` | PROVED |
| With `w̄ > 0`, the trait rises overall iff `c·Var(z) < β·Var_G(Z)` | `cooperation_rises_iff` | PROVED |
| Equivalently, iff `c·E_G[Var_g(z)] < (β − c)·Var_G(Z)`: between-group variance times net competition strength exceeds the expected within-group cost | `cooperation_rises_iff_between_exceeds_within` | PROVED |
| `w̄·Δz̄ = β·Var_G(Z) − c·Var(z)` (upstream `linear_public_goods_price` with intercept `w₀ − β·z̄`; new here only through the zero-sum rows above) | `competition_price` | PROVED (cf. G. R. Price (1972), "Extension of covariance selection mathematics", *Annals of Human Genetics* 35:485–490) |
| With `w̄ > 0`, the trait rises overall iff `c·Var(z) < β·Var_G(Z)` | `cooperation_rises_iff` | PROVED (cf. Price 1972 as above; W. D. Hamilton (1975), "Innate social aptitudes of man: an approach from evolutionary genetics" [verify]) |
| Equivalently, iff `c·E_G[Var_g(z)] < (β − c)·Var_G(Z)`: between-group variance times net competition strength exceeds the expected within-group cost | `cooperation_rises_iff_between_exceeds_within` | PROVED (cf. Price 1972 as above; W. D. Hamilton (1975), "Innate social aptitudes of man: an approach from evolutionary genetics" [verify]) |
| With `c > 0` and internal variation, a rise needs `β > c` and `Var_G(Z) > 0` | `rise_requires_competition_and_between_variance` | PROVED |

## 4. Structural-demographic model (`StructuralDemographic.lean`)

Our own stylised map, **in the style of** structural-demographic theory (J. A. Goldstone 1991,
*Revolution and Rebellion in the Early Modern World*, University of California Press, reissued
by Routledge 2016, doi `10.4324/9781315408620`; P. Turchin and S. A. Nefedov 2009,
*Secular Cycles*, Princeton University Press, doi `10.1515/9781400830688`; P. Turchin,
*Historical Dynamics*, Princeton University Press (2003); 2018 edition doi
`10.23943/princeton/9780691180779.001.0001`). No equation is attributed to those books.
`pop` counts commoners, `elite` counts elite individuals, `fisc` is the state's fiscal reserve,
a ledger kept by the individuals who run the state.

`pop' = pop + r·pop·(1 − pop/K)`, `elite' = (1 − δ)·elite + μ·pop`,
`fisc' = fisc + τ·pop − σ·elite`, `E* = μK/δ`.

| Claim | Declaration | Status |
|---|---|---|
| Parameters, state, one step, orbit, `E*` | `StructuralDemographic.Params`, `State`, `step`, `orbit`, `eliteStar` | DEFINITION |
| Fixed points are exactly the states with `pop = elite = 0` and any `fisc`, or `pop = K`, `elite = E*`, any `fisc`, with `τδ = σμ` (for `r, K, δ ≠ 0`) | `StructuralDemographic.step_eq_self_iff` | PROVED |
| A fixed point with positive population exists iff `τδ = σμ` | `StructuralDemographic.interior_fixed_point_iff` | PROVED |
| For `0 ≤ r ≤ 1`, one step from `[0, K]` stays in `[P, K]`; the population is monotone and bounded by `K` | `StructuralDemographic.pop_le_step_of_le`, `pop_orbit_mono` | PROVED |
| For `0 < r ≤ 1`, `0 < pop₀ ≤ K`, the population converges to `K` | `StructuralDemographic.pop_orbit_tendsto` | PROVED (convergence of this model's orbit; cf. R. M. May (1976), "Simple mathematical models with very complicated dynamics", *Nature* 261:459–467, doi 10.1038/261459a0) |
| Started at capacity, the population stays at `K` and elites follow `E* + (1 − δ)^t (E₀ − E*)` | `StructuralDemographic.pop_orbit_const`, `elite_orbit_closed_form` | PROVED |
| At capacity, with `0 < δ < 1` and `E₀ ≤ E*`: the elite-to-commoner ratio `elite/pop` ever exceeds `θ` iff `θ < μ/δ`, and once above it stays above | `StructuralDemographic.elite_overproduction_iff` | PROVED |
| At capacity, with `0 < δ < 1`, `σ ≥ 0`, `E₀ ≤ E*`, `fisc₀ ≥ 0`: the reserve ever goes negative iff `τδ < σμ` | `StructuralDemographic.fiscal_crisis_iff` | PROVED |
| At capacity (`0 < δ < 1`), every periodic orbit is a fixed point | `StructuralDemographic.periodic_at_capacity_is_fixed` | PROVED |
| For `0 < r ≤ 1`, `0 < δ < 1`, `0 < pop₀ ≤ K`, every periodic orbit is a fixed point | `StructuralDemographic.periodic_below_capacity_is_fixed` | PROVED |
| `a(t+1) = c·a(t) + b(t)`, `0 ≤ c < 1`, `b → β` implies `a → β/(1 − c)` | `StructuralDemographic.tendsto_affine_recursion` | PROVED |
| From any `0 < pop₀ ≤ K` (`0 < r ≤ 1`, `0 < δ < 1`), elites converge to `E*` | `StructuralDemographic.elite_orbit_tendsto` | PROVED |
| From any `0 < pop₀ ≤ K`, `τδ < σμ` forces a fiscal crisis whatever the initial reserve and elite numbers | `StructuralDemographic.fiscal_crisis_of_imbalance` | PROVED |
| From any `0 < pop₀ ≤ K`, `θ < μ/δ` puts the elite-to-commoner ratio `elite/pop` above `θ` from some time on | `StructuralDemographic.elite_overproduction_eventually` | PROVED |
| Below capacity the ratio `elite/pop` can exceed `μ/δ` (at `t = 0`, `elite₀ = E*`, `0 < pop₀ < K`), so the overproduction iff does not extend off capacity | `StructuralDemographic.share_above_ratio_below_capacity` | PROVED |
| With `τδ ≥ σμ` the reserve can still fall below zero when elites are many and commoners few (`r = K = μ = 1`, `δ = 1/2`, `τ = 4`, `σ = 1`, start `(1/10, 2, 0)`) | `StructuralDemographic.deficit_despite_balance_example` | ILLUSTRATION |
| Secular cycles: crisis feeds back to cut population and elites, and the sequence repeats | — | THESIS. The model has no feedback from the ledger to `pop` or `elite`. For `0 < r ≤ 1` and `0 < δ < 1`, `periodic_below_capacity_is_fixed` shows these equations alone give no cycle, so in that regime a cycle needs an added feedback, which is not formalised here. Growth rates `r > 1` are not covered here; for `r > 2` see section 7, where the commoner step oscillates by itself. |

## 5. Fission under a social-time budget (`FissionFusion.lean`)

Assumptions (stated in the definition): each individual has the same time budget `T ≥ 0`;
each relationship needs at least `τ > 0` of each partner's time; a sustainable group is one in
which every member keeps a relationship with every other member. Background on the time
constraint in human relationships: A. Sutcliffe, R. Dunbar, J. Binder, H. Arrow (2012),
*Relationships and the social brain: integrating psychological and evolutionary perspectives*,
British Journal of Psychology **103**(2), 149–168, doi `10.1111/j.2044-8295.2011.02061.x`;
G. Miritello, R. Lara, M. Cebrian, E. Moro (2013), *Limited communication capacity unveils
strategies for human interaction*, Scientific Reports **3**, 1950, doi `10.1038/srep01950`. Neither states the formula below.

| Claim | Declaration | Status |
|---|---|---|
| Sustainable group: some time allocation keeps everyone within budget and every relationship at `≥ τ` | `Sustainable` | DEFINITION |
| A group of `n` is sustainable iff `(n − 1)·τ ≤ T` | `sustainable_iff` | PROVED |
| Threshold size `⌊T/τ⌋ + 1`; sustainable iff `n ≤ ⌊T/τ⌋ + 1` | `maxGroupSize` (DEFINITION), `sustainable_iff_card_le` | PROVED |
| For `m ≥ 1`, a population of `N` can be assigned to `m` sustainable groups iff `N ≤ m·(⌊T/τ⌋ + 1)` | `fission_iff` | PROVED |
| A group of size at most twice the threshold can split into two sustainable groups | `binary_fission_of_just_over` | PROVED |
| Two disjoint groups can fuse into a sustainable group iff their sizes sum to at most the threshold | `fusion_iff` | PROVED |
| For any real sequence `n` and constant `τ`, `∑_{l<k} (n_{l+1} − n_l)·τ = (n_k − n₀)·τ` (telescoping; no society, budget or `Sustainable` in the statement) | `layered_time_uniform` | ILLUSTRATION (telescoping) |
| For non-decreasing `n` and per-layer costs `τ_l ≥ τ₀`, `∑_{l<k} (n_{l+1} − n_l)·τ_l ≥ (n_k − n₀)·τ₀` | `layered_time_ge` | ILLUSTRATION (telescoping) |
| For non-decreasing `n` and per-layer costs `τ_l ≤ τ₀`, `∑_{l<k} (n_{l+1} − n_l)·τ_l ≤ (n_k − n₀)·τ₀` | `layered_time_le` | ILLUSTRATION (telescoping) |
| Real human groups split at this threshold | — | THESIS (the formula holds under the stated assumptions; their empirical adequacy is not claimed) |

---

## 6. Cultural group selection (`CulturalGroupSelection.lean`)

Namespace `Unification.Anthro.SocialStructure.CulturalGroups`. Our stylised model
(DEFINITION): a binary cultural trait at frequency `p` in each group; conformist transmission
`p ↦ p + D·p(1 − p)(2p − 1)` (the recursion used in R. Boyd and P. J. Richerson (1985),
*Culture and the Evolutionary Process*, University of Chicago Press [verify the exact form and
page]); then island-model migration `p ↦ (1 − m)p + m·p̄`. Background for the claim that
conformity sustains the between-group differences on which group selection acts: J. Henrich
(2004), *Cultural group selection, coevolutionary processes and large-scale cooperation*,
Journal of Economic Behavior & Organization **53**(1), 3–35,
doi `10.1016/s0167-2681(03)00094-5`. Groups are large (deterministic); drift in finite groups,
which itself creates between-group variance, is not modelled. This section is the group
level only.

**Scope.** Except for the migration-alone rows, every result below is proved for two
equal-weight groups placed symmetrically about population frequency `1/2`.

| Claim | Declaration | Status |
|---|---|---|
| Conformist transmission, migration, the deviation map `f x = (1 − m)·x·(1 + D/2 − 2D x²)`, its orbit, `x*` | `conform`, `migrate`, `culturalStep`, `devOrbit`, `xStar` | DEFINITION |
| Two equal-weight groups at `1/2 ± x` stay symmetric under conformity then migration, with deviation `f x`, and still average `1/2` | `symmetric_pair_step`, `symmetric_pair_mean` | PROVED |
| Migration alone, any groups and weights summing to 1: the population frequency is preserved and the between-group variance is multiplied by exactly `(1 − m)²` (the island model) | `migrate_mean`, `migrate_between_variance` | BRIDGE |
| After `t` generations of migration alone, `V_t = (1 − m)^{2t} V₀`, which tends to 0 for `0 < m ≤ 1` | `migrateIter` (DEFINITION), `migrate_variance_iterate`, `migrate_variance_tendsto_zero` | BRIDGE |
| `f` is monotone on `[0, 1/2]` and maps it into itself (`0 ≤ D ≤ 1`, `0 ≤ m ≤ 1`); every orbit starting in `[0, 1/2]` converges to a fixed point | `culturalStep_mono`, `culturalStep_mem`, `devOrbit_tendsto_fixed` | PROVED |
| Migration alone, any groups and weights: the population frequency is preserved and the between-group variance is multiplied by exactly `(1 − m)²` | `migrate_mean`, `migrate_between_variance` | PROVED (one-step identity for this model; cf. S. Wright (1931), "Evolution in Mendelian populations", *Genetics* 16:97–159 [verify]) |
| After `t` generations of migration alone, `V_t = (1 − m)^{2t} V₀`, which tends to 0 for `0 < m ≤ 1` | `migrateIter` (DEFINITION), `migrate_variance_iterate`, `migrate_variance_tendsto_zero` | PROVED |
| `f` is monotone on `[0, 1/2]` and maps it into itself (`0 ≤ D ≤ 1`, `0 ≤ m ≤ 1`); every orbit converges to a fixed point | `culturalStep_mono`, `culturalStep_mem`, `devOrbit_tendsto_fixed` | PROVED |
| Fixed points: `x = 0` or `(1 − m)(1 + D/2) − 1 = 2D(1 − m)x²` | `culturalStep_fixed_iff` | PROVED |
| **Stationary between-group variance** (symmetric two-group system) `x*² = ((1 − m)(1 + D/2) − 1)/(2D(1 − m)) ∈ (0, 1/4]` when `0 < D`, `0 ≤ m < 1` and `(1 − m)(1 + D/2) > 1` | `stationary_variance_fixed` | PROVED |
| **Maintenance condition** (symmetric two-group system): for `0 < D ≤ 1`, `0 ≤ m < 1`, `0 < x₀ ≤ 1/2`, the between-group variance stays above some `ε > 0` for ever iff `(1 − m)(1 + D/2) > 1`, equivalently `D(1 − m) > 2m` | `variance_maintained_iff`, `maintenance_iff_D_gt` | PROVED |
| Otherwise it tends to zero (symmetric two-group system) | `variance_tendsto_zero_of_le` | PROVED |
| Under the condition every start in `(0, 1/2]` converges to `x*`, and never falls below `min(x₀, x*)` (symmetric two-group system) | `deviation_tendsto_star`, `devOrbit_ge_min` | PROVED |
| **Culture versus genes at the same migration rate** `0 < m < 1` (symmetric two-group system; the genetic decay also holds for any groups by `migrate_variance_iterate`): without conformity `V_t = (1 − m)^{2t} x₀² → 0`; with `0 < D ≤ 1`, `D(1 − m) > 2m`, `V_t ≥ min(x₀, x*)² > 0` for all `t` | `culture_beats_genes` | PROVED |
| Maintenance with more than two groups, unequal weights, or population frequency other than `1/2` | — | Not proved. |
| Two-group population with shares `(1/2 ± x)/2`; total variance `1/4`; between-group variance `x²` | `twoGroupShare`, `coopTrait` (DEFINITION), `twoGroup_total_variance`, `twoGroup_between_variance` | PROVED |
| With zero-sum competition (`GroupCompetition`), `|x| ≤ 1/2` and `c/2 < w₀` (so mean fitness `w₀ − c/2` is positive), one selection phase with faithful reproduction raises the cooperative trait's mean iff `c/4 < β x²` | `twoGroup_rises_iff` | PROVED |
| **Main result**: one selection phase with faithful reproduction, applied at the transmission-stationary composition `1/2 ± x*` (`0 < D`, `0 ≤ m < 1`, `(1 − m)(1 + D/2) > 1`, `c/2 < w₀`), raises the cooperative trait's mean iff `c·D·(1 − m) < 2β·((1 − m)(1 + D/2) − 1)` | `stationary_cooperation_rises_iff` | PROVED-WEAKER (than "rises overall" over generations: one selection step at a composition stationary under transmission only; selection breaks the symmetry, and the coupled iteration of transmission and selection is not modelled) |
| If `0 < D ≤ 1`, `0 ≤ m < 1`, `(1 − m)(1 + D/2) ≤ 1`, `c > 0` and `c/2 < w₀`, then from any start `0 ≤ x₀ ≤ 1/2`, from some generation on the selection phase lowers the cooperative trait's mean at every composition transmission produces | `unmaintained_cooperation_eventually_declines` | PROVED |
| Cooperation rises over many generations under coupled transmission and selection | — | Not modelled. |
| Real human groups meet `D(1 − m) > 2m` | — | THESIS. With `D ≤ 1` the condition needs `m < 1/3`. |

## 7. Oscillations for fast growth (`SecularCycles.lean`)

Same model as section 4, with `r > 2`. The population step has a period-2 orbit (the
period-doubling of the logistic map: R. M. May (1976), *Simple mathematical models with very
complicated dynamics*, Nature **261**(5560), 459–467, doi `10.1038/261459a0`).

| Claim | Declaration | Status |
|---|---|---|
| Rescaled by `x = rP/((1 + r)K)`, the commoner step is `x ↦ (1 + r)x(1 − x)` | `StructuralDemographic.popStep_conjugate` | PROVED (change of variables for this model; it lands in the logistic family, cf. May 1976, as above) |
| Commoner step; 2-cycle points `P± = K(r + 2 ± √(r² − 4))/(2r)`; elite number `E₊` at the `P₊` phase; period-2 state | `StructuralDemographic.popStep`, `popPlus`, `popMinus`, `eliteTwo`, `twoState` | DEFINITION |
| For `r > 2`, `K > 0`: `0 < P₋ < P₊` and one step swaps them (the logistic period-2 orbit, in this model's coordinates) | `StructuralDemographic.popTwoCycle` | BRIDGE |
| For `r > 2`, `K > 0`: `0 < P₋ < P₊` and one step swaps them | `StructuralDemographic.popTwoCycle` | PROVED (two-cycle of this model's step; cf. May 1976, as above, on period-2 points of the logistic map) |
| Over any two-step return with positive commoner numbers, the ledger returns only if `τδ = σμ` | `StructuralDemographic.two_periodic_forces_balance` | PROVED |
| Two steps from the period-2 state return commoners and elites, and move the reserve by `Δ = (P₊ + P₋)(τ − σμ/δ)` | `StructuralDemographic.twoState_step_step` | PROVED |
| **For `r > 2`, `K > 0`, `0 < δ < 1`: a non-fixed state with positive commoners that returns after two steps exists iff `τδ = σμ`** | `StructuralDemographic.two_cycle_iff` | PROVED |
| Off the knife edge, commoners and elites oscillate with period 2 while the reserve drifts by `n·Δ` over `2n` steps | `StructuralDemographic.oscillation_fisc_drift` | PROVED |
| If `τδ < σμ` the oscillating system still reaches fiscal crisis | `StructuralDemographic.oscillation_fiscal_crisis` | PROVED |
| Stability of the 2-cycle | — | Not proved. |
| Secular cycles (generational swings driven by state breakdown feeding back on population and elites) | — | THESIS. The oscillation proved here comes from fast commoner growth overshooting carrying capacity, with elites and ledger following; the breakdown feedback is not in the model. |

## 8. Group competition of any shape (`NonlinearCompetition.lean`)

Model (DEFINITION, `groupBenefitFitness`): `w i = w₀ − c·z i + A(grp i)`, with `A g` any
group-level payoff received by every member of group `g`.

| Claim | Declaration | Status |
|---|---|---|
| Weighted means and covariances depend only on values where the weight is non-zero | `wMean_congr_support`, `wCov_congr_support` | PROVED |
| With faithful transmission (`z' = z`), weights non-negative and summing to 1, and `w̄ ≠ 0`: `w̄·Δz̄ = Cov_G(A, Z) − c·Var(z)` for any group payoff `A` (the Price equation for this fitness) | `group_benefit_price` | BRIDGE |
| With `w̄ > 0`, the trait rises iff `c·Var(z) < Cov_G(A, Z)`; `A` need not be zero-sum, so this covers non-zero-sum payoffs | `group_benefit_rises_iff` | PROVED |
| The linear payoff `β(Z_g − c₀)` has `Cov_G = β·Var_G(Z)`, recovering `cooperation_rises_iff` | `linear_payoff_cov` | PROVED |
| Weights summing to 1: `2·Cov(a, b) = ∑_g ∑_h Q_g Q_h (a_g − a_h)(b_g − b_h)` | `wCov_double_sum` | BRIDGE |
| Weighted Chebyshev: with weights non-negative and summing to 1, a non-decreasing payoff `φ(Z_g)` (or non-decreasing on a set containing all `Z_g`) has `Cov_G(φ∘Z, Z) ≥ 0` | `wCov_comp_monotone_nonneg`, `wCov_comp_monotoneOn_nonneg` | BRIDGE |
| With `w̄ > 0`, `c > 0`, within-group variation and equal group means, the trait cannot rise, whatever `A` | `rise_requires_between_variance` | PROVED |
| `w̄·Δz̄ = Cov_G(A, Z) − c·Var(z)` for any group payoff `A` | `group_benefit_price` | PROVED (this model's fitness `w = w₀ − c·z + A`; cf. G. R. Price (1970), "Selection and covariance", *Nature* 227:520–521, doi 10.1038/227520a0) |
| With `w̄ > 0`, the trait rises iff `c·Var(z) < Cov_G(A, Z)`; `A` need not be zero-sum, so this covers non-zero-sum payoffs | `group_benefit_rises_iff` | PROVED (cf. G. R. Price (1970), "Selection and covariance", *Nature* 227:520–521, doi 10.1038/227520a0) |
| The linear payoff `β(Z_g − c₀)` has `Cov_G = β·Var_G(Z)`, recovering `cooperation_rises_iff` | `linear_payoff_cov` | PROVED (linearity of covariance; cf. Price 1972 as above; W. D. Hamilton (1975), "Innate social aptitudes of man: an approach from evolutionary genetics" [verify]) |
| `2·Cov(a, b) = ∑_g ∑_h Q_g Q_h (a_g − a_h)(b_g − b_h)` | `wCov_double_sum` | PROVED |
| Weighted Chebyshev: a monotone payoff `φ(Z_g)` (or monotone on a set containing all `Z_g`) has `Cov_G(φ∘Z, Z) ≥ 0` | `wCov_comp_monotone_nonneg`, `wCov_comp_monotoneOn_nonneg` | PROVED (weighted, one sequence the identity; cf. Chebyshev's sum inequality) |
| With `c > 0`, within-group variation and equal group means, the trait cannot rise, whatever `A` | `rise_requires_between_variance` | PROVED |
| Contest share `R·Z_g^a / ∑_h Q_h Z_h^a` (Tullock form: G. Tullock, *Efficient Rent Seeking*, in *Efficient Rent-Seeking* (2001), Springer, doi `10.1007/978-1-4757-5055-3_2` [verify the original 1980 publication]) | `contestShare` | DEFINITION |
| The contest conserves the prize: weighted total `R` (constant-sum) | `contestShare_total` | PROVED |
| For `R ≥ 0`, `a ≥ 0`, non-negative group means, positive denominator: `Cov_G(share, Z) ≥ 0` | `contest_cov_nonneg` | PROVED |
| Under the contest, with `w̄ > 0`, the trait rises iff `c·Var(z) < Cov_G(share, Z)` | `contest_rises_iff` | PROVED (instance of `group_benefit_rises_iff`) |
| A closed form of `Cov_G(share, Z)` in terms of `Var_G(Z)` for `a ≠ 1` | — | Not proved; only its sign. |

---

## Targets attempted and what did not go through

* All five targets have proved results. Three points fall short of a stronger form, and are
  recorded rather than overstated:
  * The cultural group selection iff evaluates one selection step at the composition the
    transmission dynamics produce; selection and transmission are not iterated jointly.
  * The structural-demographic iff theorems (overproduction, fiscal crisis) are proved at
    carrying capacity. From an arbitrary start below capacity only the sufficient directions
    hold, and the doc says why the converses fail.
  * No secular-cycle theorem is claimed. For `0 < r ≤ 1` and `0 < δ < 1` the equations have
    no periodic orbit other than a fixed point; for `r > 2` they have an explicit period-2
    oscillation (section 7), which is a full-model 2-cycle only on the knife edge
    `τδ = σμ`, and which comes from fast growth, not from breakdown feedback. `1 < r ≤ 2`
    is not covered.
* Multilevel selection is proved for linear zero-sum competition (section 3) and for a group
  payoff of any shape, zero-sum or not (section 8).
