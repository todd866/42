# Throughline: one Lean spine from nine-fourths into 42

## The account

The two repositories are meant to read as one formal library with a single direction of
flow. `nine-fourths` (Lake package `whole`) is the root: it holds the general mathematics,
the physics and the theory of measurement, the lemmas that do not mention people.
`42` sits on top of it and holds the arts: law, ethics, anthropology, literature,
economics and games, where persons act and the lemmas are applied to what they do. A
result in 42 is on the spine when a chain of theorem uses leads from it down to an
upstream theorem; a module that only imports Mathlib is a separate island, however good
its proofs.

The spine is already thick in two places. The upstream Price equation
(`Unification.Anthro.Price`) carries the evolutionary anthropology: Hamilton's rule,
group competition, war and altruism, dual inheritance, cultural group selection. The
upstream multilevel society (`Unification.Anthro.Nested`) carries social structure and
layer ratios, and the upstream error-management threshold
(`Unification.Anthro.ErrorManagement`) carries the decision modules. The upstream game
core (`Games.Core`, `Games.Replicator`) carries part of the game theory (ESS, replicator
stability).

Elsewhere the same mathematics was proved again, locally, without the spine: a second
population variance, a second Tullock contest, a second partition hierarchy, a second
copy of the commander's veto payoff. The bridges in `lean/Throughline/` prove such pairs
to be one result, so that the local copy hangs from the upstream statement instead of
standing beside it. They do not change the originals.

How each 42 domain reaches the root, as of this branch (counts in the generated tables
below). Most 42 modules still have no import path to the upstream package at all: they
import Mathlib only. A bridge cannot change that, because the bridge imports the original
and not the other way round. What a bridge does is prove, in a module that is on the
spine, that the original's statement is an instance of (or equal to) an upstream one; the
gap table flags those modules as `bridged`. Closing a gap for good means the original
module itself importing the upstream statement, which is for the module's owners or for
the upstream-move queue below.

- **Anthropology.** The best-connected domain: the evolutionary, social-structure and
  decision modules import and use the Price equation, the multilevel society and the
  error-management threshold. Bridged here: segmentary lineages (`Segmentary`), the elite
  contest (`EliteContest`) and multiplicative luck (`MultiplicativeLuck`). Still islands:
  most of behaviour, codes, commons, culture, demography, family, foraging, property,
  religion and states.
- **Games.** `Games.Core` and `Games.Replicator` carry the ESS and replicator results.
  Bridged here: the assortment form of Hamilton's rule (`CooperationRules`). Most
  signalling, bargaining and repeated-game modules are Mathlib-only.
- **Economics.** No module imports upstream. Bridged here: the political-economy layer
  (`FortyTwo.PoliticalEconomy`), whose veto decision is proved to be the upstream
  error-management decision. The mechanism-design modules (`FortyTwo.Economics.*`) are
  islands.
- **Literature.** No module imports upstream; all use the political-economy layer and
  the primitives. Bridged here: Billy Budd (`vere_decision_iff_error_management`).
- **Law, core.** No path yet.
- **Ethics.** One module has an import path: `Ethics.FortyTwoBridge`, through
  `Anthro.PoliticalEconomy.RulesAndGood` (generated list below).
  `FortyTwo.Traditions.CrossTradition` imports the core modules; the other five `Ethics.*`
  modules import neither.
- **The cheapest single target** is the core module `FortyTwo.Primitives`: all 23 literature
  modules, `FortyTwo.Law.GuardrailBridge` and `FortyTwo.Traditions.CrossTradition` import it,
  directly or through the political-economy layer or the guardrails (as do 4 other core,
  14 bridge, 9 anthropology and 1 economics modules), so one upstream import there would put
  them all on an import path. It would not reach the other three law modules
  or the five `Ethics.*` modules.

The organising rule for future work: a new 42 module either uses an upstream theorem, or
names in its docs the upstream statement it would rest on, or is listed below as a gap.

## Bridges proved (`lean/Throughline/`)

Module path note: the bridges live in `lean/Throughline/*.lean` (Lake library
`Throughline`, Lean namespace `Unification.Throughline.*`). The path
`lean/Unification/Throughline/` was tried first; the upstream package already owns the
`Unification` module root, and Lake then looks for the files inside the upstream package.

Labels follow the repository rules: PROVED means the Lean statement is the sentence;
DEFINITION means a construction or an unfolding. No bridge restates a published result,
so none is labelled BRIDGE.

| Declaration | Statement in words | Label |
|---|---|---|
| `Unification.Throughline.Hamilton.hamilton_sign` | If `W > 0`, `V > 0` and `W·Δ = V·(r·b − c)`, then `Δ > 0` iff `c < r·b`. The regression and assortment forms below are derived through it; the group form is not (see `group_rule_of_regression_rule`). | PROVED |
| `Unification.Throughline.Hamilton.regression_form_instance` | The regression-form rule of `Anthro.LifeHistory.Hamilton` (faithful transmission), derived from its identity through `hamilton_sign`. | PROVED |
| `Unification.Throughline.Hamilton.assortment_gap` | In the assortment model of `CooperationRules`, cooperator payoff minus defector payoff is `r·b − c` at every frequency (the payoffs unfolded). | DEFINITION |
| `Unification.Throughline.Hamilton.assortment_form_instance` | At any one frequency, cooperators earn more iff `c/b < r`, derived through `hamilton_sign`. | PROVED |
| `Unification.Throughline.Hamilton.assortment_pointwise_iff_uniform` | The pointwise condition equals the all-frequencies condition of `kin_favoured_iff`. | PROVED |
| `Unification.Throughline.Hamilton.linear_group_model_isLeastSquares` | In the linear group-benefit model `w = w₀ − c·z + b·Z_group`, `(w₀, −c, b)` is a least-squares fit of `w` on own and group-mean trait, when the weights are nonnegative. | PROVED |
| `Unification.Throughline.Hamilton.regression_relatedness_eq_between_share` | In that model, with `b ≠ 0`, `w̄ ≠ 0`, `Var(z) ≠ 0`: the regression relatedness of `Hamilton.lean` equals `Var_G(Z)/Var(z)`, the coefficient of the upstream group rule. | PROVED |
| `Unification.Throughline.Hamilton.group_rule_of_regression_rule` | The conclusion of the upstream `hamilton_rule_from_price` (adding `b ≠ 0`), obtained by applying the 42 regression rule `hamilton_genotypic` to the linear group model and rewriting the relatedness with `regression_relatedness_eq_between_share`, not through `hamilton_sign`; that rewrite uses the upstream identity `linear_public_goods_price`, so this is a second route, not an independent proof. | PROVED |
| `Unification.Throughline.Contest.elite_payoff_eq_contestShare` | The elite-contest payoff `V·x/(x+S) − x` is the group-contest share at exponent 1 with unit weights, minus own spending. | PROVED |
| `Unification.Throughline.Contest.elite_positions_fully_allocated` | With nonzero total spending, winnings add up to the prize, derived from `contestShare_total`. | PROVED |
| `Unification.Throughline.Threshold.affine_threshold_iff` | With positive slope, `0 ≤ slope·t − cost` iff `cost/slope ≤ t`. | PROVED |
| `Unification.Throughline.Threshold.emt_gain_affine` | The error-management gain from acting is `(cFP + cFN)·p − cFP` (the costs unfolded). | DEFINITION |
| `Unification.Throughline.Threshold.emt_from_affine` | The upstream error-management rule, re-derived from `affine_threshold_iff`. | PROVED |
| `Unification.Throughline.Threshold.veto_gain_affine` | The commander's gain from enforcing the veto is `(hUnsup − hVeto)·ℓ − cReview` (the payoff unfolded). | DEFINITION |
| `Unification.Throughline.Threshold.commanderPayoff_copies_agree` | The swarm-veto and political-economy `commanderPayoff` definitions are the same function. | DEFINITION |
| `Unification.Throughline.Threshold.veto_decision_iff_error_management` | For every liability share `ℓ`, enforcing the veto is privately optimal iff the error-management rule acts at posterior `ℓ` with costs `cFP = cReview`, `cFN = (hUnsup − hVeto) − cReview`. | PROVED |
| `Unification.Throughline.Threshold.veto_decision_iff_error_management'` | The same for the political-economy copy used by the literature modules. | PROVED |
| `Unification.Throughline.Threshold.veto_threshold_eq_emtThreshold` | `cReview/(hUnsup − hVeto) = emtThreshold cReview ((hUnsup − hVeto) − cReview)`. | PROVED |
| `Unification.Throughline.Threshold.vere_decision_iff_error_management` | In any `BellipotentCase` of the Billy Budd module, Vere's veto decision at accountability share `ℓ` is the error-management decision with `cFP` the mutiny-risk cost and `cFN` the harm saved less that cost (a statement about the model; the identification with the novel is that module's CONJECTURE). | PROVED |
| `Unification.Throughline.Threshold.veto_threshold_from_emt` | With `0 < cReview < hUnsup − hVeto`, the swarm-veto threshold theorem, derived from the upstream `emt_act_optimal_iff`. | PROVED |
| `Unification.Throughline.Segmentary.ancSetoid` | Persons related at level `l`: same `l`-th ancestor. | DEFINITION |
| `Unification.Throughline.Segmentary.lineageSociety` | A lineage whose level-0 ancestor identifies persons and whose level-`D` ancestor is shared is an upstream `MultilevelSociety` of depth `D`. | DEFINITION |
| `Unification.Throughline.Segmentary.part_eq_group` | Its level-`l` unit containing `x` is exactly the segment `group L l x`. | PROVED |
| `Unification.Throughline.Segmentary.segment_card_le_pow` | If each unit has at most `b` child units, every level-`l` segment has at most `b^l` members (instance of `card_part_le_pow_of_branching`). | PROVED |
| `Unification.Throughline.Luck.popMean_eq_wMean` | The population mean of `MultiplicativeLuck` is the upstream `wMean` with uniform weights. | PROVED |
| `Unification.Throughline.Luck.popVar_eq_wVar` | Its population variance is the upstream `wVar` with uniform weights. | PROVED |
| `Unification.Throughline.Luck.pooled_log_wealth_wVar_bounded` | Pooling at rate `τ ∈ (0, 1]` bounds the upstream variance of log wealth by `log(N/τ)²/4` after any positive number of rounds. | PROVED |
| `Unification.Throughline.Luck.pooled_log_wealth_wVar_mem` | That variance lies in `[0, log(N/τ)²/4]` (lower end from the upstream `wVar_nonneg`). | PROVED |

What the bridges do not show. `hamilton_sign` is elementary; its value is that the
regression and assortment rules now provably share it. The group rule is linked to the
regression rule by the relatedness identity, not by `hamilton_sign`. The assortment coefficient `r` of `CooperationRules` is not
shown to equal a regression relatedness of any population (that would need a pair
population model). The veto/error-management identity is a reparametrisation of one
decision, not an empirical claim that commanders reason about error costs.

## Duplicated structure

Found and bridged (above): Hamilton's rule (three forms); Tullock contest (elite
contest and group contest share); the affine decision threshold (error management and
the commander's veto, and the two copies of the veto payoff); partition hierarchies
(segmentary lineage and multilevel society); population variance (pooling bound and the
Price-equation variance).

Found, not bridged here:

- Literal copies: the honour-culture thresholds (`reliabilityThreshold`,
  `legitimacyThreshold`, `honour_iff_reliability_below_threshold`,
  `honour_iff_legitimacy_below_threshold`) appear both in
  `Anthro/PoliticalEconomy/HonourCulture.lean` and `FortyTwo/PoliticalEconomy.lean`.
- `Unification.Signalling.GameTheory.GroupSelection.price_identity` proves a between/within decomposition
  for the donation game by direct algebra; it is an instance of the upstream
  `multilevel_price_expanded` once groups are written as a partition of individuals.
- `Signalling.Games.CostlySignals` (continuous Spence/Riley, over ℝ) and upstream
  `Unification.Signalling.Classical` (two-type Spence–Grafen, over ℚ) state the
  separating-equilibrium condition separately.
- `Anthro.Property.Bourgeois` checks ESS conditions by hand; upstream `Games.Replicator`
  has the ESS definition that `Signalling.Games.ESS` already uses.

Further candidates whose modules have not yet reached the main branch
(to bridge when they land): the smoke-detector principle as an instance of the error-management
threshold; the all-pay auction (potlatch), the Tullock contest and the war of attrition
as one contest family; hold-up in law as the incomplete-contracts underinvestment
result; reputation in the Kreps–Wilson game, reputation repair and trust asymmetry in
law as one Bayesian-updating lemma; threshold adoption models (Granovetter, badge
adoption) with the local-convention spread on a ring; Zipf and Kelly-type growth with
multiplicative luck (log-wealth variance).

## Upstream-move queue (nine-fourths PR candidates, in order)

General lemmas in 42 that do not mention people. All 14 rows below have now been upstreamed
into `nine-fourths` (`v2026.12.09-spine`) and rewired in `42` so that the consumer theorems
derive directly from `whole`, reducing modules with no import path to `whole` from 291 to 218
of 351 non-aggregator modules (generated tables below).

| # | General lemma | Current 42 location | Target in nine-fourths | Why first |
|---|---|---|---|---|
| 1 | `hamilton_sign` | `lean/Throughline/Hamilton.lean` | `Unification/Anthro/Price.lean`, beside `hamilton_rule_from_price` | One line; makes the regression and assortment forms upstream corollaries |
| 2 | `affine_threshold_iff`, `emt_gain_affine` | `lean/Throughline/Threshold.lean` | `Unification/Anthro/ErrorManagement.lean` | One lemma behind every cost-ratio threshold (veto, exit, honour, polygyny) |
| 3 | `popMean_eq_wMean`, `popVar_eq_wVar`; `sum_sq_dev_le`, `popVar_le` (Popoviciu bound) restated for `wVar` | `lean/Throughline/Luck.lean`, `lean/Anthro/Commons/MultiplicativeLuck.lean` | `Unification/Anthro/Price.lean` (proposed name `wVar_le_of_bounds`) | Statistics on the upstream variance; removes the second variance |
| 4 | `wCov_double_sum`, `wCov_comp_monotone_nonneg`, `wCov_comp_monotoneOn_nonneg` (weighted Chebyshev sum inequality) | `lean/Anthro/SocialStructure/NonlinearCompetition.lean` | `Unification/Anthro/Price.lean` | Pure inequality on `wCov` |
| 5 | `IsLeastSquares`, `NormalEquations`, `isLeastSquares_iff_normalEquations`, `wCov_regression_decomp`, `isLeastSquares_cramer`, `relatedness` | `lean/Anthro/LifeHistory/Hamilton.lean` | new `Unification/Anthro/Regression.lean` (proposed) | Weighted least squares; then the regression Hamilton rule and the group rule are both upstream |
| 6 | `lineageSociety`, `part_eq_group` (a chain of maps whose kernels refine gives a multilevel society) | `lean/Throughline/Segmentary.lean` | `Unification/Anthro/Nested.lean` (proposed name `MultilevelSociety.ofMapChain`) | Generic partition-chain construction |
| 7 | `contestShare`, `contestShare_total`, `contest_cov_nonneg`; `tullock_nash`, `nash_unique`, `nash_rent` | `lean/Anthro/SocialStructure/NonlinearCompetition.lean`, `lean/Anthro/States/EliteContest.lean` | new `Games/Contest.lean` (proposed) | Contest success functions are general game theory; all-pay and attrition join here |
| 8 | Discounted payoff sums: `disc`, `summable_disc`, `disc_const`, `disc_mono`, `disc_split`; `tsum_first` | `lean/Signalling/Games/GrimTrigger.lean`, `lean/Signalling/Games/CooperationRules.lean` | `Games/Core.lean` | Geometric discounting, used by every repeated game |
| 9 | Fixed point and convergence of an affine recursion `x ↦ a·x + b`, `|a| < 1`: `Anthro.Culture.Ratchet.stationary_fixed` (`stepA ρ μ p = (ρ − μ)·p + μ`), `Anthro.LifeHistory.DualInheritance.stationary_unique_fixed` and `tendsto_stationary` (through its `meanStep_affine`) | `lean/Anthro/Culture/Ratchet.lean`, `lean/Anthro/LifeHistory/DualInheritance.lean` | new `Unification/AffineRecursion.lean` (proposed) | One contraction lemma for both stationary states |
| 10 | Two-state chain stationarity `Unification.Signalling.GameTheory.StochasticStability.stationary_unique` (detailed balance `π_B q_BA = π_A q_AB` and uniqueness) | `lean/Signalling/Games/StochasticStability.lean` | `Games/Replicator.lean` or a new `Unification/MarkovChain.lean` (proposed) | Markov-chain stationarity is not social science |
| 11 | Fixed points of one-dimensional replicator-type maps: `Unification.Anthro.Power.Asabiya.frontier_fixed_iff` (logistic rate `r·S·(1 − S)` vanishes iff `S ∈ {0, 1}`), `Anthro.Behaviour.Conformist.conform_fixed_iff` (`p + D·p(1 − p)(2p − 1)` fixes exactly `0, 1/2, 1`) | `lean/Anthro/Power/Asabiya.lean`, `lean/Anthro/Behaviour/Conformist.lean` | `Games/Replicator.lean` | Replicator dynamics already live there |
| 12 | Best-response spread on a ring: `Unification.Signalling.GameTheory.LocalConventions.block_spread`, `block_iterate`, `spread_all` (a block of two or more `A`s grows by one at each end when `d − b < a − c`) | `lean/Signalling/Games/LocalConventions.lean` | new `Unification/Contagion.lean` (proposed) | The spread lemma that threshold-adoption models would share |
| 13 | Jensen-type inequalities `Anthro.Demography.QuantityQuality.log_jensen`, `Anthro.Family.ParentOffspring.valuation_concave` | `lean/Anthro/Demography/QuantityQuality.lean`, `lean/Anthro/Family/ParentOffspring.lean` | `Unification/Anthro/` (a concavity helper) or Mathlib | Concavity facts with no social content |
| 14 | Leslie matrix and Euler–Lotka root: `positive_eigenvalue_unique`, `leslie_eigen_of_lotka`, `lotka_of_leslie_eigen` | `lean/Anthro/LifeHistory/Leslie.lean`, `lean/Anthro/LifeHistory/EulerLotka.lean` | new `Unification/Anthro/Demography.lean` (proposed) | Linear algebra of age structure |

Already upstream and used from 42 (no move needed): the Price equation and its
multilevel forms, the multilevel society and scaling ratios, the error-management
threshold, the ESS and replicator core, the Spence–Grafen two-type signalling model, the
Landauer probability distributions used by the badge modules.

## Graph, spine and gaps

Generated from source by `python3 tools/depgraph.py --update-doc` (graph in
`data/throughline/graph.json`). Re-run after merging new modules.

<!-- BEGIN GENERATED by tools/depgraph.py --update-doc -->

### Counts

| Measure | Value |
|---|---|
| `modules_42` | 395 |
| `modules_42_non_aggregator` | 351 |
| `modules_upstream_reached` | 27 |
| `declarations_42` | 6543 |
| `theorems_42` | 3764 |
| `import_edges` | 818 |
| `use_edges` | 500 |
| `cross_domain_theorem_uses` | 2354 |
| `isolated` | 205 |
| `isolated_without_throughline` | 206 |

### Spine status by domain

`theorem-spine`: a chain of theorem uses (not only definitions) leads to an upstream theorem. `import-spine`: an import chain reaches upstream but no theorem-use chain does. `gap`: no import path to upstream at all. `gap-bridged`: a gap module whose declarations a `Throughline` bridge uses together with upstream theorems; its own imports are unchanged, so it is still counted as a gap.

| Domain | theorem-spine | import-spine | gap | of which gap-bridged |
|---|---|---|---|---|
| anthro | 49 | 16 | 107 | 1 |
| bridge | 9 | 9 | 0 | 0 |
| core | 1 | 0 | 4 | 0 |
| economics | 1 | 0 | 24 | 0 |
| ethics | 1 | 1 | 5 | 0 |
| games | 19 | 1 | 37 | 0 |
| law | 0 | 0 | 34 | 0 |
| literature | 25 | 1 | 7 | 0 |

### Domain-to-domain link matrix

Rows link to columns. A cell counts module pairs joined by an import or by a theorem use (each kind counted once per pair).

| from \ to | anthro | economics | law | games | literature | ethics | bridge | core | 9/4 |
|---|---|---|---|---|---|---|---|---|---|
| anthro | · | 1 | 0 | 8 | 0 | 0 | 5 | 19 | 116 |
| economics | 0 | · | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| law | 2 | 0 | · | 2 | 0 | 0 | 0 | 4 | 0 |
| games | 0 | 0 | 0 | · | 0 | 0 | 0 | 0 | 55 |
| literature | 23 | 40 | 0 | 12 | · | 0 | 6 | 57 | 0 |
| ethics | 2 | 2 | 0 | 0 | 4 | · | 3 | 7 | 1 |
| bridge | 14 | 11 | 0 | 2 | 2 | 0 | · | 31 | 11 |
| core | 0 | 2 | 4 | 0 | 0 | 0 | 6 | · | 0 |

Weakest pairs (no link in either direction): economics–games, economics–law, games–ethics, law–bridge, law–ethics, law–literature, law–upstream-9/4, literature–upstream-9/4.

### Isolated modules (205)

No import or theorem use to or from another domain.

- `Anthro.Ageing`: Hamilton, Menopause, Pleiotropy, Soma
- `Anthro.Appetite`: BingeCycle, Ratchet, Rebound, SetPoint
- `Anthro.Assemblies`: Council, Insurance, MedianVoter, Sortition
- `Anthro.Behaviour`: EmbodiedCapital, HuntingSignal, RiskSensitive
- `Anthro.Cities`: KulaCycle, Scaling, Schelling, Zipf
- `Anthro.Codes`: CodeSubstitution, HierarchyCodes, Landau, MeasuredFlatness, Prestige, WinnerLoser, WinnerLoserRandom
- `Anthro.Commons`: Gini, Ostrom, Tragedy
- `Anthro.Culture`: Internalisation, Language, Markers, Tasmania, Writing
- `Anthro.Decisions`: ScoringGap, TakeTheBest, TwoResolutions
- `Anthro.Demography`: TimeBudget
- `Anthro.Epidemics`: CommunitySize, FinalSize, GroupSize
- `Anthro.Family`: OperationalSexRatio, PolygynyThreshold, TriversWillard
- `Anthro.Foraging`: FoodSharing, IdealFree, MarginalValue, PreyChoice
- `Anthro.Gifts`: GiftExchange, Kula, Potlatch, Reciprocity
- `Anthro.Honour`: Deterrence, FeudScale
- `Anthro.KinshipAlgebra`: Exchange, Sections, Weil
- `Anthro.Legibility`: BigMan, ExitVoice, TaxCode
- `Anthro.LifeHistory`: ForceOfSelection, Grandmother, SexRatio, SmithFretwell
- `Anthro.Mating`: Assortative, Bateman, Runaway
- `Anthro.Medicine`: Fever, Mismatch, Resistance
- `Anthro.Mind`: LowMood, SocialRank, Variance
- `Anthro.Multilevel`: Aggregation, BachelorThreat, FlatVsTiered, Infanticide, Socioecology
- `Anthro.PoliticalEconomy`: AuthorityGradient, HonourCulture, Monopoly, RuleLifecycle, Scapegoat
- `Anthro.Property`: Bourgeois, MarriageRights, Tenure
- `Anthro.Rearing`: Charnov, SecretaryDerived, Weaning
- `Anthro.Regimes`: Coups, Democratisation, Tipping
- `Anthro.Religion`: ClassicalPilots, RulingsAndDrift
- `Anthro.Ritual`: BelievedMonitoring, CRED, CostlyRitual, RitualReach
- `Anthro.Scaling`: Codes, FlatBound, Layers, MeasuredFlat
- `Anthro.Selectorate`: Core, Forecast, Handbook, Loyalty, Survival
- `Anthro.SocialStructure`: SecularCycles, StructuralDemographic
- `Anthro.States`: Circumscription, FlatPower
- `Ethics`: DyadicDeontic, GewirthPGC, GodelOntological, InputOutput, SemanticalEmbedding
- `FortyTwo.Economics`: Arrow, Auctions, BankRuns, BilateralTrade, Bondareva, Coase, Condorcet, EfficiencyWage, GibbardSatterthwaite, KiyotakiWright, Lemons, MatchingIncentives, May, NashBargaining, PrincipalAgent, PropertyRights, PublicGood, Reputation, RevenueEquivalence, Ricardo, Shapley, Tournament, Welfare
- `FortyTwo.Law.Enforcement`: Becker, Community, Compliance, Constitution, Contagion, Corruption, Displacement, Dixit, Ellickson, Holdup, Lockin, Plea, Protection, Record, Reputation, Trust
- `FortyTwo.Law.Medicolegal`: Causation
- `FortyTwo.Law.War`: Ambiguity, Bargaining, Commitment, Escalation, Legitimacy, Linkage, NegativeSum, PowerTransition, PrivateInfo, Threats, Trap, Triangle
- `Signalling.Games`: AgreeToDisagree, ArgmaxUniform, ChainStore, CodeReach, Connections, Contagion, Coordination, CorrelatedEq, CostlySignals, EmailGame, FolkTheorem, FudenbergLevine, GroupSelection, ImperfectMonitoring, IndependentReplies, KeyPlayer, KrepsWilson, KrepsWilsonEq, Lewis, ManyPlayerReplies, MultiSelection, NetworkReciprocity, NoEquilibrium, OneShot, OutsideOption, PublicGoods, RandomGames, RubinsteinSPE, Selection, StackelbergReply, ToughPartners, WarOfAttrition, WeakTies
- `Signalling.Games.Axelrod`: ClusterInvasion, CollectiveStability, ErrorsAndWSLS, NiceProvocable

### Spine gaps, cheapest first (218)

Every module with no import path to upstream. Rank: already bridged first, then a sibling module in the same folder that imports the spine (an import away), then shared rare vocabulary with an upstream module that 42 already reaches (a hint, not a proof of fit).

| # | Module | Bridged by | Sibling on spine | Nearest upstream module (vocabulary) | Shared words |
|---|---|---|---|---|---|
| 1 | `Anthro.Legibility.Segmentary` | `Throughline.Segmentary` | no | `Unification.Anthro.Price` | group, level |
| 2 | `FortyTwo.Primitives` | — | yes | `Unification.Alignment.Readout` | behaviours, claim, coordinate, dropped, future, futures |
| 3 | `FortyTwo.Corpus` | — | yes | `Unification.Anthro.ErrorManagement` | act, more, action, full, knowledge |
| 4 | `Signalling.Games.NetworkReciprocity` | — | yes | `Unification.Spine.RingContagion` | block, pay, reverts, true |
| 5 | `Signalling.Games.RubinsteinSPE` | — | yes | `Unification.TimeFromReversibleWhole` | bdd, bool, lower, succ |
| 6 | `Anthro.Behaviour.HuntingSignal` | — | yes | `Unification.Signalling.Classical` | crossing, separating, free, single |
| 7 | `FortyTwo.Guardrails` | — | yes | `Unification.Anthro.ErrorManagement` | dominates, gain, optimum, under |
| 8 | `Signalling.Games.CostlySignals` | — | yes | `Unification.Signalling.Classical` | honest, separating, spence |
| 9 | `Anthro.Decisions.ScoringGap` | — | yes | `Unification.Alignment.Readout` | feasible, maximiser, readout |
| 10 | `FortyTwo.DebtOverride` | — | yes | `Unification.Anthro.ErrorManagement` | dominates, optimal, optimum |
| 11 | `FortyTwo.GraeberWengrow.OnKings` | — | yes | `Unification.FeedbackBound` | code, swap, strictly |
| 12 | `Anthro.Family.TriversWillard` | — | yes | `Unification.Anthro.ErrorManagement` | optimal, optimum, threshold |
| 13 | `Anthro.Multilevel.Infanticide` | — | yes | `Unification.Anthro.ErrorManagement` | optimal, gain, threshold |
| 14 | `Ethics.DyadicDeontic` | — | yes | `Unification.FeedbackBound` | ideal, abs, ext |
| 15 | `Ethics.SemanticalEmbedding` | — | yes | `Unification.TimeFromReversibleWhole` | valid, equiv, forall |
| 16 | `FortyTwo.GraeberWengrow.Debt` | — | yes | `Unification.Anthro.ErrorManagement` | negative, full, positive |
| 17 | `FortyTwo.Literature.MelianDialogue` | — | yes | `Unification.NeuroMeasure` | can, share, split |
| 18 | `Signalling.Games.GroupSelection` | — | yes | `Unification.Anthro.Price` | group, price, within |
| 19 | `Signalling.Games.IndependentReplies` | — | yes | `Games.Core` | col, pure, set |
| 20 | `Signalling.Games.OneShot` | — | yes | `Unification.TimeFromReversibleWhole` | prefix, succ, update |
| 21 | `Anthro.Mind.Variance` | — | yes | `Unification.Spine.Concavity` | concave, jensen |
| 22 | `Ethics.GewirthPGC` | — | yes | `Unification.NeuroMeasure` | mod, non |
| 23 | `FortyTwo.Literature.KingLear` | — | yes | `Unification.Anthro.ErrorManagement` | bias, more |
| 24 | `FortyTwo.Literature.Othello` | — | yes | `Unification.Signalling.Classical` | informative, sender |
| 25 | `Signalling.Games.CrawfordSobel` | — | yes | `Unification.Signalling.Classical` | informative, receiver |
| 26 | `Signalling.Games.FocalPoints` | — | yes | `Unification.FeedbackBound` | code, delta |
| 27 | `Anthro.Commons.Tragedy` | — | yes | `Unification.Anthro.Nested` | exceeds, optimum |
| 28 | `Anthro.LifeHistory.SmithFretwell` | — | yes | `Unification.Anthro.Nested` | parent, optimum |
| 29 | `Anthro.Mind.LowMood` | — | yes | `Unification.Anthro.ErrorManagement` | optimal, threshold |
| 30 | `Anthro.Mind.SocialRank` | — | yes | `Unification.Signalling.Classical` | pays, cheap |
| 31 | `Anthro.Multilevel.BachelorThreat` | — | yes | `Unification.Anthro.ErrorManagement` | optimal, gain |
| 32 | `Anthro.Multilevel.Socioecology` | — | yes | `Games.Contest` | contest, share |
| 33 | `Anthro.SocialStructure.StructuralDemographic` | — | yes | `Games.Replicator` | orbit, periodic |
| 34 | `Anthro.States.Circumscription` | — | yes | `Unification.TimeFromReversibleWhole` | valid, after |
| 35 | `FortyTwo.GraeberWengrow.ValueTheory` | — | yes | `Unification.Alignment.Readout` | status, readout |
| 36 | `Signalling.Games.ChainStore` | — | yes | `Unification.FeedbackBound` | outcome, chain |
| 37 | `Signalling.Games.Contagion` | — | yes | `Unification.Anthro.Nested` | tree, count |
| 38 | `Signalling.Games.FudenbergLevine` | — | yes | `Unification.TimeFromReversibleWhole` | post, count |
| 39 | `Signalling.Games.KrepsWilsonEq` | — | yes | `Unification.TimeFromReversibleWhole` | post, succ |
| 40 | `Signalling.Games.PublicGoods` | — | yes | `Unification.FeedbackBound` | beats, free |
| 41 | `Anthro.Cities.Schelling` | — | yes | `Unification.TimeFromReversibleWhole` | same, succ |
| 42 | `Anthro.Power.Lanchester` | — | yes | `Unification.NeuroMeasure` | equal, invariant |
| 43 | `Ethics.InputOutput` | — | yes | `Unification.Engine.Performativity` | strictly, system |
| 44 | `FortyTwo.GraeberWengrow.BullshitJobs` | — | yes | `Unification.NeuroMeasure` | empirical, real |
| 45 | `FortyTwo.GraeberWengrow.WengrowMonsters` | — | yes | `Unification.Engine.Performativity` | strictly, system |
| 46 | `Signalling.Games.ArgmaxUniform` | — | yes | `Unification.Anthro.Nested` | set, subset |
| 47 | `Signalling.Games.ManyPlayerReplies` | — | yes | `Games.Core` | pure, set |
| 48 | `Anthro.Ageing.Soma` | — | yes | `Unification.Anthro.ErrorManagement` | optimal |
| 49 | `Anthro.Behaviour.EmbodiedCapital` | — | yes | `Unification.Anthro.ErrorManagement` | optimal |
| 50 | `Anthro.Behaviour.RiskSensitive` | — | yes | `Games.RockPaperScissors` | tie |
| 51 | `Anthro.Cities.Scaling` | — | yes | `Unification.TimeFromReversibleWhole` | per |
| 52 | `Anthro.Commons.Ostrom` | — | yes | `Games.RockPaperScissors` | regime |
| 53 | `Anthro.Culture.Internalisation` | — | yes | `Games.RockPaperScissors` | regime |
| 54 | `Anthro.Culture.Tasmania` | — | yes | `Unification.FeedbackBound` | delta |
| 55 | `Anthro.Decisions.TakeTheBest` | — | yes | `Games.Core` | first |
| 56 | `Anthro.Decisions.TwoResolutions` | — | yes | `Unification.Anthro.ErrorManagement` | bayes |
| 57 | `Anthro.Demography.MarriagePayments` | — | yes | `Games.Replicator` | stable |
| 58 | `Anthro.Demography.TimeBudget` | — | yes | `Unification.Alignment.Readout` | feasible |
| 59 | `Anthro.Epidemics.FinalSize` | — | yes | `Unification.Anthro.Nested` | size |
| 60 | `Anthro.Family.OperationalSexRatio` | — | yes | `Unification.Anthro.ErrorManagement` | more |
| 61 | `Anthro.LifeHistory.SexRatio` | — | yes | `Unification.Anthro.ErrorManagement` | fraction |
| 62 | `Anthro.Medicine.Mismatch` | — | yes | `Unification.Anthro.Nested` | exceeds |
| 63 | `Anthro.Power.ReverseDominance` | — | yes | `Games.Replicator` | stable |
| 64 | `Anthro.Rearing.Charnov` | — | yes | `Games.Core` | general |
| 65 | `Anthro.Rearing.SecretaryDerived` | — | yes | `Unification.Anthro.ErrorManagement` | optimal |
| 66 | `Anthro.SocialStructure.SecularCycles` | — | yes | `Unification.Anthro.ErrorManagement` | minus |
| 67 | `Anthro.States.FlatPower` | — | yes | `Games.Replicator` | stable |
| 68 | `Anthro.States.Olson` | — | yes | `Unification.Anthro.ErrorManagement` | optimal |
| 69 | `FortyTwo.Literature.GreatExpectations` | — | yes | `Unification.Alignment.Readout` | conjecture |
| 70 | `FortyTwo.Literature.JuliusCaesar` | — | yes | `Games.Replicator` | stable |
| 71 | `FortyTwo.Literature.Middlemarch` | — | yes | `Unification.Alignment.Readout` | conjecture |
| 72 | `FortyTwo.Literature.PrideAndPrejudice` | — | yes | `Games.Replicator` | stable |
| 73 | `Signalling.Games.AgreeToDisagree` | — | yes | `Unification.TimeFromReversibleWhole` | post |
| 74 | `Signalling.Games.CodeReach` | — | yes | `Unification.AlignmentArrow` | coord |
| 75 | `Signalling.Games.Connections` | — | yes | `Games.Replicator` | stable |
| 76 | `Signalling.Games.Coordination` | — | yes | `Unification.Anthro.Nested` | coordination |
| 77 | `Signalling.Games.CorrelatedEq` | — | yes | `Games.Replicator` | mix |
| 78 | `Signalling.Games.EmailGame` | — | yes | `Unification.Anthro.Nested` | prefers |
| 79 | `Signalling.Games.FolkTheorem` | — | yes | `Unification.Spine.RingContagion` | pay |
| 80 | `Signalling.Games.ImperfectMonitoring` | — | yes | `Unification.TimeFromReversibleWhole` | post |
| 81 | `Signalling.Games.IndirectReciprocity` | — | yes | `Games.Core` | disc |
| 82 | `Signalling.Games.KeyPlayer` | — | yes | `Games.Contest` | effort |
| 83 | `Signalling.Games.KrepsWilson` | — | yes | `Unification.Anthro.ErrorManagement` | posterior |
| 84 | `Signalling.Games.Lewis` | — | yes | `Unification.Signalling.Classical` | pooling |
| 85 | `Signalling.Games.MultiSelection` | — | yes | `Unification.AlignmentArrow` | coord |
| 86 | `Signalling.Games.OutsideOption` | — | yes | `Unification.Spine.MarkovChain` | stationary |
| 87 | `Signalling.Games.RandomGames` | — | yes | `Unification.Anthro.ErrorManagement` | fraction |
| 88 | `Signalling.Games.Rubinstein` | — | yes | `Unification.FeedbackBound` | beats |
| 89 | `Signalling.Games.Selection` | — | yes | `Unification.AlignmentArrow` | coord |
| 90 | `Signalling.Games.StackelbergReply` | — | yes | `Unification.Spine.RingContagion` | reply |
| 91 | `Signalling.Games.WarOfAttrition` | — | yes | `Unification.FeedbackBound` | beats |
| 92 | `Signalling.Games.WeakTies` | — | yes | `Unification.Signalling.Classical` | weak |
| 93 | `Anthro.Epidemics.CommunitySize` | — | yes | `Games.Replicator` | antitone |
| 94 | `Anthro.Epidemics.GroupSize` | — | yes | `Unification.Anthro.ErrorManagement` | optimum |
| 95 | `Anthro.Family.PolygynyThreshold` | — | yes | `Games.Contest` | share |
| 96 | `Anthro.Medicine.Fever` | — | yes | `Unification.Anthro.ErrorManagement` | optimum |
| 97 | `Anthro.Rearing.Weaning` | — | yes | `Unification.Anthro.ErrorManagement` | optimum |
| 98 | `Signalling.Games.NoEquilibrium` | — | yes | `Unification.AlignmentArrow` | update |
| 99 | `Signalling.Games.ToughPartners` | — | yes | `Games.Replicator` | subset |
| 100 | `Anthro.Cities.KulaCycle` | — | yes | — |  |
| 101 | `Anthro.Medicine.Resistance` | — | yes | — |  |
| 102 | `Ethics.GodelOntological` | — | yes | — |  |
| 103 | `FortyTwo.Economics.Matching` | — | no | `Unification.TimeFromReversibleWhole` | bijective, after, injective, succ |
| 104 | `Anthro.Codes.CodeSubstitution` | — | no | `Unification.FeedbackBound` | beats, code, swap |
| 105 | `Anthro.Honour.HostMeal` | — | no | `Unification.Signalling.Classical` | pooling, pools, separating |
| 106 | `Anthro.Scaling.FlatBound` | — | no | `Unification.Anthro.Nested` | size, tree, hierarchy |
| 107 | `FortyTwo.Law.Enforcement.Displacement` | — | no | `Unification.Anthro.ErrorManagement` | less, more, full |
| 108 | `FortyTwo.Law.Enforcement.Holdup` | — | no | `Unification.Anthro.ErrorManagement` | dominates, optimal, threshold |
| 109 | `Anthro.Appetite.SetPoint` | — | no | `Games.Replicator` | stable, gain, trajectory |
| 110 | `Anthro.Assemblies.MedianVoter` | — | no | `Unification.FeedbackBound` | beats, abs, strictly |
| 111 | `Anthro.Foraging.FoodSharing` | — | no | `Unification.NeuroMeasure` | shared, share, split |
| 112 | `Anthro.Foraging.PreyChoice` | — | no | `Unification.Anthro.ErrorManagement` | optimal, gain, threshold |
| 113 | `FortyTwo.Economics.Reputation` | — | no | `Unification.Anthro.ErrorManagement` | posterior, full, threshold |
| 114 | `Anthro.Assemblies.Sortition` | — | no | `Unification.Anthro.Nested` | four, size |
| 115 | `Anthro.Gifts.Potlatch` | — | no | `Unification.TimeFromReversibleWhole` | above, rich |
| 116 | `Anthro.Legibility.TaxCode` | — | no | `Unification.Alignment.Readout` | coordinate, kept |
| 117 | `Anthro.Ritual.BelievedMonitoring` | — | no | `Unification.Signalling.Classical` | belief, paid |
| 118 | `Anthro.Ritual.CRED` | — | no | `Games.Replicator` | invasion, replicator |
| 119 | `Anthro.Ritual.RitualReach` | — | no | `Unification.Alignment.Readout` | feasible, reach |
| 120 | `FortyTwo.Law.Enforcement.Plea` | — | no | `Unification.Signalling.Classical` | pooling, separating |
| 121 | `FortyTwo.Law.Enforcement.Reputation` | — | no | `Unification.Signalling.Classical` | break, keep |
| 122 | `FortyTwo.Law.Medicolegal.ConsentCode` | — | no | `Unification.FeedbackBound` | code, outcome |
| 123 | `FortyTwo.Law.War.Threats` | — | no | `Unification.Signalling.Classical` | pays, separating |
| 124 | `Anthro.Codes.HierarchyCodes` | — | no | `Unification.Anthro.Nested` | size, hierarchy |
| 125 | `Anthro.Codes.Landau` | — | no | `Unification.Anthro.Nested` | three, count |
| 126 | `Anthro.Codes.MeasuredFlatness` | — | no | `Unification.Anthro.Nested` | lift, chain |
| 127 | `Anthro.Legibility.BigMan` | — | no | `Unification.Signalling.Classical` | pooling, free |
| 128 | `Anthro.Property.Inheritance` | — | no | `Unification.Anthro.Nested` | size, count |
| 129 | `Anthro.Property.Tenure` | — | no | `Unification.Anthro.ErrorManagement` | optimal, gain |
| 130 | `Anthro.Selectorate.Core` | — | no | `Unification.Anthro.ErrorManagement` | optimal, threshold |
| 131 | `Anthro.Selectorate.Forecast` | — | no | `Unification.FeedbackBound` | beats, weighted |
| 132 | `FortyTwo.Economics.Arrow` | — | no | `Unification.FeedbackBound` | code, ext |
| 133 | `FortyTwo.Economics.Coase` | — | no | `Unification.Anthro.ErrorManagement` | dominates, action |
| 134 | `FortyTwo.Economics.GibbardSatterthwaite` | — | no | `Unification.Anthro.Price` | comm, linear |
| 135 | `FortyTwo.Economics.PropertyRights` | — | no | `Games.Core` | first, split |
| 136 | `FortyTwo.Law.Enforcement.Dixit` | — | no | `Unification.TimeFromReversibleWhole` | valid, succ |
| 137 | `FortyTwo.Law.Medicolegal.Causation` | — | no | `Unification.NeuroMeasure` | non, within |
| 138 | `FortyTwo.Law.War.Trap` | — | no | `Unification.TimeFromReversibleWhole` | sided, succ |
| 139 | `Anthro.Assemblies.Council` | — | no | `Games.Replicator` | antitone, subset |
| 140 | `Anthro.Foraging.IdealFree` | — | no | `Games.Replicator` | from, gain |
| 141 | `Anthro.Property.Bourgeois` | — | no | `Games.Replicator` | ess, pure |
| 142 | `Anthro.Selectorate.Survival` | — | no | `Unification.NeuroMeasure` | bounds, share |
| 143 | `FortyTwo.Economics.Auctions` | — | no | `Unification.Engine.Performativity` | dominant, strictly |
| 144 | `FortyTwo.Economics.BilateralTrade` | — | no | `Games.Replicator` | discrete, exact |
| 145 | `FortyTwo.Law.Enforcement.Record` | — | no | `Unification.Anthro.ErrorManagement` | optimum, threshold |
| 146 | `FortyTwo.Law.War.Conflict` | — | no | `Unification.Anthro.ErrorManagement` | gain, threshold |
| 147 | `FortyTwo.Law.War.Triangle` | — | no | `Unification.NeuroMeasure` | share, split |
| 148 | `Anthro.Appetite.Ratchet` | — | no | `Unification.TwoOscillatorLock` | drift |
| 149 | `Anthro.Assemblies.Insurance` | — | no | `Unification.Anthro.Nested` | size |
| 150 | `Anthro.Codes.Prestige` | — | no | `Games.Replicator` | stable |
| 151 | `Anthro.Codes.WinnerLoser` | — | no | `Unification.NeuroMeasure` | rank |
| 152 | `Anthro.Codes.WinnerLoserRandom` | — | no | `Games.Core` | first |
| 153 | `Anthro.Foraging.MarginalValue` | — | no | `Games.Core` | first |
| 154 | `Anthro.Gifts.GiftExchange` | — | no | `Unification.Spine.MarkovChain` | balance |
| 155 | `Anthro.Gifts.Kula` | — | no | `Games.Replicator` | reaches |
| 156 | `Anthro.Gifts.Reciprocity` | — | no | `Unification.Anthro.Price` | group |
| 157 | `Anthro.Honour.Deterrence` | — | no | `Unification.Signalling.Classical` | pays |
| 158 | `Anthro.Honour.FeudScale` | — | no | `Unification.Signalling.Record` | binary |
| 159 | `Anthro.KinshipAlgebra.Sections` | — | no | `Games.Core` | first |
| 160 | `Anthro.KinshipAlgebra.Weil` | — | no | `Games.Replicator` | orbit |
| 161 | `Anthro.Legibility.ExitVoice` | — | no | `Games.Replicator` | stays |
| 162 | `Anthro.Mating.Assortative` | — | no | `Unification.Spine.MarkovChain` | stationary |
| 163 | `Anthro.Mating.Bateman` | — | no | `Unification.Anthro.Regression` | decomp |
| 164 | `Anthro.Property.MarriageRights` | — | no | `Unification.Signalling.Record` | floor |
| 165 | `Anthro.Regimes.Democratisation` | — | no | `Unification.TimeFromReversibleWhole` | valid |
| 166 | `Anthro.Regimes.Tipping` | — | no | `Games.Replicator` | stable |
| 167 | `Anthro.Ritual.CostlyRitual` | — | no | `Games.Replicator` | stays |
| 168 | `Anthro.Scaling.Codes` | — | no | `Unification.Alignment.Readout` | feasible |
| 169 | `Anthro.Scaling.Layers` | — | no | `Unification.Anthro.Nested` | layer |
| 170 | `Anthro.Scaling.MeasuredFlat` | — | no | `Unification.NeuroMeasure` | sample |
| 171 | `Anthro.Selectorate.Handbook` | — | no | `Unification.FeedbackBound` | small |
| 172 | `Anthro.Selectorate.Loyalty` | — | no | `Games.RockPaperScissors` | regime |
| 173 | `FortyTwo.Economics.Bondareva` | — | no | `Unification.Spine.LeslieMatrix` | weights |
| 174 | `FortyTwo.Economics.Condorcet` | — | no | `Unification.Anthro.ErrorManagement` | accuracy |
| 175 | `FortyTwo.Economics.EfficiencyWage` | — | no | `Unification.Signalling.Classical` | wage |
| 176 | `FortyTwo.Economics.KiyotakiWright` | — | no | `Games.Core` | response |
| 177 | `FortyTwo.Economics.Lemons` | — | no | `Unification.TimeFromReversibleWhole` | above |
| 178 | `FortyTwo.Economics.MatchingIncentives` | — | no | `Unification.Alignment.Readout` | reach |
| 179 | `FortyTwo.Economics.May` | — | no | `Unification.Anthro.ErrorManagement` | more |
| 180 | `FortyTwo.Economics.PrincipalAgent` | — | no | `Games.Contest` | effort |
| 181 | `FortyTwo.Economics.PublicGood` | — | no | `Unification.Alignment.Readout` | feasible |
| 182 | `FortyTwo.Economics.RevenueEquivalence` | — | no | `Games.Core` | first |
| 183 | `FortyTwo.Economics.Ricardo` | — | no | `Unification.Alignment.Readout` | feasible |
| 184 | `FortyTwo.Economics.Shapley` | — | no | `Unification.FeedbackBound` | swap |
| 185 | `FortyTwo.Economics.Tournament` | — | no | `Unification.Spine.RingContagion` | spread |
| 186 | `FortyTwo.Economics.Welfare` | — | no | `Games.Core` | first |
| 187 | `FortyTwo.Law.Enforcement.Becker` | — | no | `Unification.Alignment.Readout` | feasible |
| 188 | `FortyTwo.Law.Enforcement.Community` | — | no | `Unification.Signalling.Classical` | honest |
| 189 | `FortyTwo.Law.Enforcement.Compliance` | — | no | `Unification.Signalling.Record` | floor |
| 190 | `FortyTwo.Law.Enforcement.Constitution` | — | no | `Unification.Signalling.Classical` | pays |
| 191 | `FortyTwo.Law.Enforcement.Contagion` | — | no | `Unification.NeuroMeasure` | kernel |
| 192 | `FortyTwo.Law.Enforcement.Corruption` | — | no | `Unification.Signalling.Classical` | wage |
| 193 | `FortyTwo.Law.Enforcement.Lockin` | — | no | `Unification.Alignment.Readout` | reach |
| 194 | `FortyTwo.Law.Enforcement.Protection` | — | no | `Unification.Anthro.ErrorManagement` | optimal |
| 195 | `FortyTwo.Law.Enforcement.Trust` | — | no | `Unification.Signalling.SelfOpaque` | needs |
| 196 | `FortyTwo.Law.GuardrailBridge` | — | no | `Unification.Anthro.ErrorManagement` | dominates |
| 197 | `FortyTwo.Law.Medicolegal.Consent` | — | no | `Unification.Anthro.Regression` | independent |
| 198 | `FortyTwo.Law.War.Bargaining` | — | no | `Games.RockPaperScissors` | side |
| 199 | `FortyTwo.Law.War.Escalation` | — | no | `Games.Contest` | effort |
| 200 | `FortyTwo.Law.War.Legitimacy` | — | no | `Games.Replicator` | stable |
| 201 | `FortyTwo.Law.War.Linkage` | — | no | `Unification.Anthro.ErrorManagement` | fails |
| 202 | `FortyTwo.Law.War.NegativeSum` | — | no | `Unification.Anthro.ErrorManagement` | negative |
| 203 | `FortyTwo.Law.War.PowerTransition` | — | no | `Unification.Anthro.Nested` | prefers |
| 204 | `FortyTwo.Law.War.PrivateInfo` | — | no | `Unification.Anthro.ErrorManagement` | optimal |
| 205 | `Anthro.Appetite.Rebound` | — | no | `Unification.AlignmentArrow` | time |
| 206 | `Anthro.Honour.Feud` | — | no | `Games.Replicator` | cont |
| 207 | `Anthro.KinshipAlgebra.Exchange` | — | no | `Unification.AlignmentArrow` | order |
| 208 | `Anthro.Mating.Runaway` | — | no | `Games.Replicator` | trajectory |
| 209 | `Anthro.Mating.Secretary` | — | no | `Unification.Anthro.Price` | bounds |
| 210 | `Anthro.Regimes.Coups` | — | no | `Games.Core` | split |
| 211 | `FortyTwo.Economics.NashBargaining` | — | no | `Games.Replicator` | gain |
| 212 | `FortyTwo.Law.War.Balance` | — | no | `Unification.NeuroMeasure` | equal |
| 213 | `Anthro.Appetite.BingeCycle` | — | no | — |  |
| 214 | `Anthro.Honour.Compensation` | — | no | — |  |
| 215 | `FortyTwo.Economics.BankRuns` | — | no | — |  |
| 216 | `FortyTwo.Law.Enforcement.Ellickson` | — | no | — |  |
| 217 | `FortyTwo.Law.War.Ambiguity` | — | no | — |  |
| 218 | `FortyTwo.Law.War.Commitment` | — | no | — |  |

### Shortest import path to the spine (modules that have one)

- `Anthro.Ageing.Hamilton`: `Anthro.LifeHistory.ForceOfSelection` → `Anthro.LifeHistory.EulerLotka` → `Unification.Spine.LeslieMatrix`
- `Anthro.Ageing.Menopause`: `Anthro.LifeHistory.ForceOfSelection` → `Anthro.LifeHistory.EulerLotka` → `Unification.Spine.LeslieMatrix`
- `Anthro.Ageing.Pleiotropy`: `Anthro.LifeHistory.ForceOfSelection` → `Anthro.LifeHistory.EulerLotka` → `Unification.Spine.LeslieMatrix`
- `Anthro.Badge`: `Unification.Anthro.ErrorManagement`
- `Anthro.Behaviour.Conformist`: `Games.Replicator`
- `Anthro.Cities.Zipf`: `Anthro.Commons.MultiplicativeLuck` → `Unification.Anthro.Price`
- `Anthro.Commons.Gini`: `Anthro.Commons.MultiplicativeLuck` → `Unification.Anthro.Price`
- `Anthro.Commons.MultiplicativeLuck`: `Unification.Anthro.Price`
- `Anthro.Culture.Language`: `Anthro.Culture.Ratchet` → `Unification.Spine.AffineRecursion`
- `Anthro.Culture.Markers`: `Anthro.Behaviour.Conformist` → `Games.Replicator`
- `Anthro.Culture.Ratchet`: `Unification.Spine.AffineRecursion`
- `Anthro.Culture.Writing`: `Anthro.Culture.Ratchet` → `Unification.Spine.AffineRecursion`
- `Anthro.Decisions.ErrorManagementSDT`: `Unification.Anthro.ErrorManagement`
- `Anthro.Decisions.LessIsMore`: `Unification.Anthro.ErrorManagement`
- `Anthro.Demography.QuantityQuality`: `Unification.Spine.Concavity`
- `Anthro.Epidemics.KinCare`: `Anthro.LifeHistory.Hamilton` → `Unification.Anthro.Price`
- `Anthro.Family.ParentOffspring`: `Unification.Spine.Concavity`
- `Anthro.LifeHistory.DualInheritance`: `Unification.Spine.AffineRecursion`
- `Anthro.LifeHistory.EulerLotka`: `Unification.Spine.LeslieMatrix`
- `Anthro.LifeHistory.ForceOfSelection`: `Anthro.LifeHistory.EulerLotka` → `Unification.Spine.LeslieMatrix`
- `Anthro.LifeHistory.Grandmother`: `Anthro.LifeHistory.EulerLotka` → `Unification.Spine.LeslieMatrix`
- `Anthro.LifeHistory.Hamilton`: `Unification.Anthro.Price`
- `Anthro.LifeHistory.Leslie`: `Unification.Spine.LeslieMatrix`
- `Anthro.Medicine.SmokeDetector`: `Unification.Anthro.ErrorManagement`
- `Anthro.Mind.AnxietyCalibration`: `Anthro.Medicine.SmokeDetector` → `Unification.Anthro.ErrorManagement`
- `Anthro.Multilevel.Aggregation`: `Anthro.SocialStructure.FissionFusion` → `Unification.Anthro.Price`
- `Anthro.Multilevel.DeepStructure`: `Unification.Anthro.Nested`
- `Anthro.Multilevel.FlatVsTiered`: `Anthro.SocialStructure.FissionFusion` → `Unification.Anthro.Price`
- `Anthro.Multilevel.PatchFission`: `Anthro.Badge` → `Unification.Anthro.ErrorManagement`
- `Anthro.PoliticalEconomy.AuthorityGradient`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.ChannelSaturation`: `Unification.Landauer`
- `Anthro.PoliticalEconomy.DebtCodeLayer`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.PoliticalEconomy.HistoryStack`: `Unification.Engine.Performativity`
- `Anthro.PoliticalEconomy.HonourCulture`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.LayeredStack`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.Monopoly`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.PoliticalReligion`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.RuleLifecycle`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.PoliticalEconomy.RulesAndGood`: `Unification.Alignment.Readout`
- `Anthro.PoliticalEconomy.Scapegoat`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.SynchronyPrimitive`: `Unification.AlignmentArrow`
- `Anthro.PoliticalEconomy.Tiers`: `Unification.Anthro.Nested`
- `Anthro.PoliticalEconomy.VoluntarySignal`: `Unification.Anthro.ErrorManagement`
- `Anthro.PoliticalEconomy.WeaponsBadges`: `Unification.Signalling.Classical`
- `Anthro.Power.Asabiya`: `Games.Replicator`
- `Anthro.Power.WarAltruism`: `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
- `Anthro.Rearing.Alloparenting`: `Anthro.LifeHistory.Hamilton` → `Unification.Anthro.Price`
- `Anthro.Religion.ClassicalPilots`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.Religion.RulingsAndDrift`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.Religion.UndefinedGood`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.SocialStructure.CulturalGroupSelection`: `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
- `Anthro.SocialStructure.FissionFusion`: `Unification.Anthro.Price`
- `Anthro.SocialStructure.GroupCompetition`: `Unification.Anthro.Price`
- `Anthro.SocialStructure.LayerRatios`: `Anthro.SocialStructure.NestedLayers` → `Unification.Anthro.Nested`
- `Anthro.SocialStructure.NestedLayers`: `Unification.Anthro.Nested`
- `Anthro.SocialStructure.NonlinearCompetition`: `Games.Contest`
- `Anthro.States.EliteContest`: `Games.Contest`
- `Anthro.Swarm.CertifiedCompression`: `Unification.Signalling.Classical`
- `Anthro.Swarm.MissionCommand`: `Unification.Anthro.Nested`
- `Anthro.Swarm.Readout`: `Unification.Anthro.ErrorManagement`
- `Anthro.Swarm.Veto`: `Unification.Anthro.ErrorManagement`
- `Ethics.FortyTwoBridge`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `FortyTwo.Alignment.Disclosure`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Ageing`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Aviation`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Ethics`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Functor`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Historiography`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Immune`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Quantum`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Bridge.Schema`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Catalogue.LiteratureBatch2Trials`: `FortyTwo.Catalogue.Matcher` → `FortyTwo.Catalogue.Structures` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Catalogue.Matcher`: `FortyTwo.Catalogue.Structures` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Catalogue.OpaqueTrials`: `FortyTwo.Catalogue.Matcher` → `FortyTwo.Catalogue.Structures` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Catalogue.Structures`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Catalogue.TraditionsBatch2Trials`: `FortyTwo.Catalogue.Matcher` → `FortyTwo.Catalogue.Structures` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.GraeberWengrow.AnarchistAnthropology`: `FortyTwo.GraeberWengrow.DawnOfEverything` → `FortyTwo.Bridge.Historiography` → `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.GraeberWengrow.DawnOfEverything`: `FortyTwo.Bridge.Historiography` → `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.GraeberWengrow.Synthesis`: `FortyTwo.Bridge.Schema` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.GraeberWengrow.UtopiaOfRules`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Antigone`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Bacchae`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.BhagavadGita`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.BillyBudd`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.BleakHouse`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.CrossWork`: `FortyTwo.Literature.Antigone` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.DerProcess`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.DonQuixote`: `FortyTwo.Literature.MeasureForMeasure` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Frankenstein`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.GrandInquisitor`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.GulliversTravels`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.HeartOfDarkness`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Iliad`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Inferno`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.IvanIlyich`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.LesMiserables`: `FortyTwo.Literature.Antigone` → `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Macbeth`: `Anthro.States.EliteContest` → `Games.Contest`
- `FortyTwo.Literature.MeasureForMeasure`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.MerchantOfVenice`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.MonteCristo`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.NjalsSaga`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Odyssey`: `Signalling.Games.GrimTrigger` → `Games.Core`
- `FortyTwo.Literature.OedipusRex`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.Oresteia`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.ParadiseLost`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.Literature.ThePrince`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `FortyTwo.PoliticalEconomy`: `Unification.Anthro.ErrorManagement`
- `FortyTwo.Traditions.CrossTradition`: `FortyTwo.PoliticalEconomy` → `Unification.Anthro.ErrorManagement`
- `Signalling.ByResolution`: `Unification.Signalling.Record`
- `Signalling.Games.Axelrod.ClusterInvasion`: `Signalling.Games.Axelrod.CollectiveStability` → `Signalling.Games.CooperationRules` → `Games.Core`
- `Signalling.Games.Axelrod.CollectiveStability`: `Signalling.Games.CooperationRules` → `Games.Core`
- `Signalling.Games.Axelrod.ErrorsAndWSLS`: `Signalling.Games.Axelrod.NiceProvocable` → `Signalling.Games.Axelrod.ClusterInvasion` → `Signalling.Games.Axelrod.CollectiveStability` → `Signalling.Games.CooperationRules` → `Games.Core`
- `Signalling.Games.Axelrod.NeutralDrift`: `Games.Replicator`
- `Signalling.Games.Axelrod.NiceProvocable`: `Signalling.Games.Axelrod.ClusterInvasion` → `Signalling.Games.Axelrod.CollectiveStability` → `Signalling.Games.CooperationRules` → `Games.Core`
- `Signalling.Games.Commitment`: `Games.Core`
- `Signalling.Games.CooperationRules`: `Games.Core`
- `Signalling.Games.ESS`: `Games.Replicator`
- `Signalling.Games.Exploitable`: `Games.RockPaperScissors`
- `Signalling.Games.GrimTrigger`: `Games.Core`
- `Signalling.Games.LocalConventions`: `Unification.Spine.RingContagion`
- `Signalling.Games.OpaqueCommitment`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.PricedRecord`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.ReplicatorStability`: `Signalling.Games.ESS` → `Games.Replicator`
- `Signalling.Games.SelfForecast`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.StochasticStability`: `Unification.Spine.MarkovChain`
- `Signalling.Games.ZeroSumCycles`: `Games.RockPaperScissors`
- `Signalling.PhysicsLinks.Honesty`: `Unification.Landauer`
- `Signalling.Resolution`: `Unification.Landauer`
- `Throughline.Contest`: `Games.Contest`
- `Throughline.Hamilton`: `Unification.Anthro.Price`
- `Throughline.Luck`: `Unification.Anthro.Price`
- `Throughline.Segmentary`: `Anthro.SocialStructure.NestedLayers` → `Unification.Anthro.Nested`
- `Throughline.Threshold`: `Unification.Anthro.ErrorManagement`

<!-- END GENERATED -->

## Training-set export

`python3 tools/throughline_export.py` writes `data/throughline/pairs.jsonl`: one record
per theorem with its Lean statement, docstring, label (from the docs table row, else the
docstring's opening label word), the docs row in words, and its cross-domain theorem
links. Every field is extracted from the repository; a theorem with no docs row has
`doc: null`.
