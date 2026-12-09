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

How each 42 domain reaches the root, as of this branch:

- **Anthropology.** Through the Price equation, the multilevel society and the
  error-management threshold (direct imports and uses), and now through the bridges:
  segmentary lineages are multilevel societies; the elite contest is the group contest;
  the pooling bound on log wealth is a bound on the upstream variance.
- **Games.** Through `Games.Core`/`Games.Replicator` for ESS and replicator results. The
  assortment form of Hamilton's rule (`CooperationRules`) now reaches the Price equation
  through `Throughline.Hamilton`. Most signalling, bargaining and repeated-game modules
  are still Mathlib-only (see the gap list).
- **Economics.** The political-economy layer reaches the root through
  `Throughline.Threshold`: the commander's veto decision is the upstream
  error-management decision. The mechanism-design modules (`FortyTwo.Economics.*`:
  Arrow, auctions, matching, Gibbard–Satterthwaite) have no path yet.
- **Literature.** Every literature module uses the political-economy layer and the
  primitives. Billy Budd and Frankenstein use the veto threshold, which the bridge proves
  equal to the upstream error-management threshold. In the graph they count as `linked`
  (joined to the spine through the bridge), not `uses-spine`: their own proofs still cite
  the local copy.
- **Law and ethics.** Joined through the core guardrail and primitive modules, which reach
  the spine only through other modules; they are `linked`, not `uses-spine`. The
  mechanism-design and deontic-logic modules are the largest remaining islands.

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
| `Unification.Throughline.Hamilton.hamilton_sign` | If `W > 0`, `V > 0` and `W·Δ = V·(r·b − c)`, then `Δ > 0` iff `c < r·b`. The one lemma behind every Hamilton's rule here. | PROVED |
| `Unification.Throughline.Hamilton.regression_form_instance` | The regression-form rule of `Anthro.LifeHistory.Hamilton` (faithful transmission), derived from its identity through `hamilton_sign`. | PROVED |
| `Unification.Throughline.Hamilton.assortment_gap` | In the assortment model of `CooperationRules`, cooperator payoff minus defector payoff is `r·b − c` at every frequency. | PROVED |
| `Unification.Throughline.Hamilton.assortment_form_instance` | At any one frequency, cooperators earn more iff `c/b < r`, derived through `hamilton_sign`. | PROVED |
| `Unification.Throughline.Hamilton.assortment_pointwise_iff_uniform` | The pointwise condition equals the all-frequencies condition of `kin_favoured_iff`. | PROVED |
| `Unification.Throughline.Hamilton.linear_group_model_isLeastSquares` | In the linear group-benefit model `w = w₀ − c·z + b·Z_group`, `(w₀, −c, b)` is a least-squares fit of `w` on own and group-mean trait. | PROVED |
| `Unification.Throughline.Hamilton.regression_relatedness_eq_between_share` | In that model, with `b ≠ 0`, `w̄ ≠ 0`, `Var(z) ≠ 0`: the regression relatedness of `Hamilton.lean` equals `Var_G(Z)/Var(z)`, the coefficient of the upstream group rule. | PROVED |
| `Unification.Throughline.Hamilton.group_rule_of_regression_rule` | The upstream `hamilton_rule_from_price` conclusion, derived from the 42 regression rule (adds `b ≠ 0`). | PROVED |
| `Unification.Throughline.Hamilton.group_rule_agrees_with_upstream` | The derived rule and the upstream rule state the same condition. | PROVED |
| `Unification.Throughline.Contest.elite_payoff_eq_contestShare` | The elite-contest payoff `V·x/(x+S) − x` is the group-contest share at exponent 1 with unit weights, minus own spending. | PROVED |
| `Unification.Throughline.Contest.elite_positions_fully_allocated` | With nonzero total spending, winnings add up to the prize, derived from `contestShare_total`. | PROVED |
| `Unification.Throughline.Threshold.affine_threshold_iff` | With positive slope, `0 ≤ slope·t − cost` iff `cost/slope ≤ t`. | PROVED |
| `Unification.Throughline.Threshold.emt_gain_affine` | The error-management gain from acting is `(cFP + cFN)·p − cFP`. | PROVED |
| `Unification.Throughline.Threshold.emt_from_affine` | The upstream error-management rule, re-derived from `affine_threshold_iff`. | PROVED |
| `Unification.Throughline.Threshold.veto_gain_affine` | The commander's gain from enforcing the veto is `(hUnsup − hVeto)·ℓ − cReview`. | PROVED |
| `Unification.Throughline.Threshold.commanderPayoff_copies_agree` | The swarm-veto and political-economy `commanderPayoff` definitions are the same function. | DEFINITION |
| `Unification.Throughline.Threshold.veto_decision_iff_error_management` | For every liability share `ℓ`, enforcing the veto is privately optimal iff the error-management rule acts at posterior `ℓ` with costs `cFP = cReview`, `cFN = (hUnsup − hVeto) − cReview`. | PROVED |
| `Unification.Throughline.Threshold.veto_decision_iff_error_management'` | The same for the political-economy copy used by the literature modules. | PROVED |
| `Unification.Throughline.Threshold.veto_threshold_eq_emtThreshold` | `cReview/(hUnsup − hVeto) = emtThreshold cReview ((hUnsup − hVeto) − cReview)`. | PROVED |
| `Unification.Throughline.Threshold.veto_threshold_from_emt` | With `0 < cReview < hUnsup − hVeto`, the swarm-veto threshold theorem, derived from the upstream `emt_act_optimal_iff`. | PROVED |
| `Unification.Throughline.Segmentary.ancSetoid` | Persons related at level `l`: same `l`-th ancestor. | DEFINITION |
| `Unification.Throughline.Segmentary.lineageSociety` | A lineage whose level-0 ancestor identifies persons and whose level-`D` ancestor is shared is an upstream `MultilevelSociety` of depth `D`. | DEFINITION |
| `Unification.Throughline.Segmentary.part_eq_group` | Its level-`l` unit containing `x` is exactly the segment `group L l x`. | PROVED |
| `Unification.Throughline.Segmentary.segment_card_le_pow` | If each unit has at most `b` child units, every level-`l` segment has at most `b^l` members (instance of `card_part_le_pow_of_branching`). | PROVED |
| `Unification.Throughline.Luck.popMean_eq_wMean` | The population mean of `MultiplicativeLuck` is the upstream `wMean` with uniform weights. | PROVED |
| `Unification.Throughline.Luck.popVar_eq_wVar` | Its population variance is the upstream `wVar` with uniform weights. | PROVED |
| `Unification.Throughline.Luck.pooled_log_wealth_wVar_bounded` | Pooling at rate `τ ∈ (0, 1]` bounds the upstream variance of log wealth by `log(N/τ)²/4` after any positive number of rounds. | PROVED |

What the bridges do not show. `hamilton_sign` is elementary; its value is that the three
rules now provably share it. The assortment coefficient `r` of `CooperationRules` is not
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
- `Signalling.Games.GroupSelection.price_identity` proves a between/within decomposition
  for the donation game by direct algebra; it is an instance of the upstream
  `multilevel_price_expanded` once groups are written as a partition of individuals.
- `Signalling.Games.CostlySignals` (continuous Spence/Riley, over ℝ) and upstream
  `Unification.Signalling.Classical` (two-type Spence–Grafen, over ℚ) state the
  separating-equilibrium condition separately.
- `Anthro.Property.Bourgeois` checks ESS conditions by hand; upstream `Games.Replicator`
  has the ESS definition that `Signalling.Games.ESS` already uses.

Candidates named in the work plan whose modules have not yet reached the main branch
(to bridge when they land): the smoke-detector principle as an instance of the error-management
threshold; the all-pay auction (potlatch), the Tullock contest and the war of attrition
as one contest family; hold-up in law as the incomplete-contracts underinvestment
result; reputation in the Kreps–Wilson game, reputation repair and trust asymmetry in
law as one Bayesian-updating lemma; threshold adoption models (Granovetter, badge
adoption) with the local-convention spread on a ring; Zipf and Kelly-type growth with
multiplicative luck (log-wealth variance).

## Upstream-move queue (nine-fourths PR candidates, in order)

General lemmas in 42 that do not mention people. Each would move to nine-fourths, and
the 42 statement would then be derived from it. Nothing here edits nine-fourths.

| # | General lemma | Current 42 location | Target in nine-fourths | Why first |
|---|---|---|---|---|
| 1 | `hamilton_sign` | `lean/Throughline/Hamilton.lean` | `Unification/Anthro/Price.lean`, beside `hamilton_rule_from_price` | One line; makes every Hamilton form an upstream corollary |
| 2 | `affine_threshold_iff`, `emt_gain_affine` | `lean/Throughline/Threshold.lean` | `Unification/Anthro/ErrorManagement.lean` | One lemma behind every cost-ratio threshold (veto, exit, honour, polygyny) |
| 3 | `popMean_eq_wMean`, `popVar_eq_wVar`; `sum_sq_dev_le`, `popVar_le` (Popoviciu bound) restated for `wVar` | `lean/Throughline/Luck.lean`, `lean/Anthro/Commons/MultiplicativeLuck.lean` | `Unification/Anthro/Price.lean` (`wVar_le_of_bounds`) | Statistics on the upstream variance; removes the second variance |
| 4 | `wCov_double_sum`, `wCov_comp_monotone_nonneg`, `wCov_comp_monotoneOn_nonneg` (weighted Chebyshev sum inequality) | `lean/Anthro/SocialStructure/NonlinearCompetition.lean` | `Unification/Anthro/Price.lean` | Pure inequality on `wCov` |
| 5 | `IsLeastSquares`, `NormalEquations`, `isLeastSquares_iff_normalEquations`, `wCov_regression_decomp`, `isLeastSquares_cramer`, `relatedness` | `lean/Anthro/LifeHistory/Hamilton.lean` | new `Unification/Anthro/Regression.lean` | Weighted least squares; then the regression Hamilton rule and the group rule are both upstream |
| 6 | `lineageSociety`, `part_eq_group` (a chain of maps whose kernels refine gives a multilevel society) | `lean/Throughline/Segmentary.lean` | `Unification/Anthro/Nested.lean` (`MultilevelSociety.ofMapChain`) | Generic partition-chain construction |
| 7 | `contestShare`, `contestShare_total`, `contest_cov_nonneg`; `tullock_nash`, `nash_unique`, `nash_rent` | `lean/Anthro/SocialStructure/NonlinearCompetition.lean`, `lean/Anthro/States/EliteContest.lean` | new `Games/Contest.lean` | Contest success functions are general game theory; all-pay and attrition join here |
| 8 | Discounted geometric payoff sums in `GrimTrigger` and `CooperationRules` (feud and repeated-game lengths) | `lean/Signalling/Games/GrimTrigger.lean`, `lean/Signalling/Games/CooperationRules.lean` | `Games/Core.lean` (`discountedSum_const`) | Geometric series, used by every repeated game |
| 9 | Fixed points and convergence of affine recursions `x ↦ a·x + b`: `Ratchet.stationary_fixed`, `DualInheritance.stationary_unique_fixed`, `DualInheritance.tendsto_stationary`, `CulturalGroupSelection.devOrbit_tendsto_fixed` (to verify each is affine) | `lean/Anthro/Culture/Ratchet.lean`, `lean/Anthro/LifeHistory/DualInheritance.lean`, `lean/Anthro/SocialStructure/CulturalGroupSelection.lean` | new `Unification/AffineRecursion.lean` | One contraction lemma for several stationary states |
| 10 | Two-state Markov chain stationarity `StochasticStability.stationary_unique`; stationary-process lemmas of `Signalling.Resolution` | `lean/Signalling/Games/StochasticStability.lean`, `lean/Signalling/Resolution.lean` | `Games/Replicator.lean` or a new `Unification/MarkovChain.lean` | Markov-chain stationarity is not social science |
| 11 | One-dimensional rate-equation fixed points `Asabiya.frontier_fixed_iff`, `Conformist.conform_fixed_iff`, `StructuralDemographic.interior_fixed_point_iff` | `lean/Anthro/Power/Asabiya.lean`, `lean/Anthro/Behaviour/Conformist.lean`, `lean/Anthro/SocialStructure/StructuralDemographic.lean` | `Games/Replicator.lean` | Logistic/replicator-type fixed points |
| 12 | Contagion on a ring: `LocalConventions.block_spread`, `block_iterate`, `spread_all` (threshold spread from a seed block) | `lean/Signalling/Games/LocalConventions.lean` | new `Unification/Contagion.lean` | The contagion threshold lemma that adoption models would share |
| 13 | Jensen-type inequalities `QuantityQuality.log_jensen`, `ParentOffspring.valuation_concave` | `lean/Anthro/Demography/QuantityQuality.lean`, `lean/Anthro/Family/ParentOffspring.lean` | `Unification/Anthro/` (a concavity helper) or Mathlib | Concavity facts with no social content |
| 14 | Leslie matrix and Euler–Lotka root: `positive_eigenvalue_unique`, `leslie_eigen_of_lotka`, `lotka_of_leslie_eigen` | `lean/Anthro/LifeHistory/Leslie.lean`, `lean/Anthro/LifeHistory/EulerLotka.lean` | new `Unification/Anthro/Demography.lean` | Linear algebra of age structure |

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
| `modules_42` | 227 |
| `modules_42_non_aggregator` | 202 |
| `modules_upstream_reached` | 20 |
| `declarations_42` | 4427 |
| `theorems_42` | 2361 |
| `import_edges` | 526 |
| `use_edges` | 333 |
| `cross_domain_theorem_uses` | 1758 |
| `isolated` | 100 |
| `isolated_without_throughline` | 104 |

### Spine status (with / without the `Throughline` bridges)

`uses-spine`: a chain of theorem uses leads to an upstream theorem. `imports-spine`: an import chain reaches upstream but no theorem is used. `bridged`: a `Throughline` bridge uses this module's declarations together with upstream theorems. `linked`: connected to upstream only through other modules' uses (undirected). `gap`: none of these.

| Domain | uses-spine | imports-spine | bridged | linked | gap | gap without bridges |
|---|---|---|---|---|---|---|
| anthro | 32 | 2 | 3 | 9 | 53 | 65 |
| bridge | 5 | 0 | 0 | 13 | 0 | 13 |
| core | 0 | 0 | 0 | 5 | 0 | 5 |
| economics | 0 | 0 | 1 | 0 | 12 | 13 |
| ethics | 1 | 0 | 0 | 5 | 1 | 2 |
| games | 11 | 0 | 1 | 0 | 21 | 22 |
| law | 0 | 0 | 0 | 4 | 0 | 4 |
| literature | 0 | 0 | 0 | 23 | 0 | 23 |

### Domain-to-domain link matrix

Rows link to columns. A cell counts module pairs joined by an import or by a theorem use (each kind counted once per pair).

| from \ to | anthro | economics | law | games | literature | ethics | bridge | core | 9/4 |
|---|---|---|---|---|---|---|---|---|---|
| anthro | · | 1 | 0 | 4 | 0 | 0 | 5 | 19 | 77 |
| economics | 0 | · | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| law | 0 | 0 | · | 0 | 0 | 0 | 0 | 4 | 0 |
| games | 0 | 0 | 0 | · | 0 | 0 | 0 | 0 | 41 |
| literature | 0 | 37 | 0 | 0 | · | 0 | 5 | 38 | 0 |
| ethics | 2 | 2 | 0 | 0 | 4 | · | 3 | 6 | 0 |
| bridge | 13 | 11 | 0 | 2 | 0 | 0 | · | 31 | 7 |
| core | 0 | 2 | 4 | 0 | 0 | 0 | 6 | · | 0 |

Weakest pairs (no link in either direction): anthro–law, anthro–literature, economics–games, economics–law, economics–upstream-9/4, ethics–upstream-9/4, games–ethics, games–literature, law–bridge, law–ethics, law–games, law–literature, law–upstream-9/4, literature–upstream-9/4.

### Isolated modules (100)

No import or theorem use to or from another domain.

- `Anthro.Behaviour`: Conformist, EmbodiedCapital, HuntingSignal, RiskSensitive
- `Anthro.Codes`: CodeSubstitution, HierarchyCodes, Landau, MeasuredFlatness, Prestige, WinnerLoser, WinnerLoserRandom
- `Anthro.Commons`: Gini, Ostrom, Tragedy
- `Anthro.Culture`: Internalisation, Markers, Ratchet, Tasmania
- `Anthro.Decisions`: ScoringGap, TakeTheBest, TwoResolutions
- `Anthro.Demography`: MarriagePayments, QuantityQuality, TimeBudget
- `Anthro.Family`: OperationalSexRatio, ParentOffspring, PolygynyThreshold, TriversWillard
- `Anthro.Foraging`: FoodSharing, IdealFree, MarginalValue, PreyChoice
- `Anthro.Legibility`: BigMan, ExitVoice, TaxCode
- `Anthro.LifeHistory`: EulerLotka, ForceOfSelection, Grandmother, Leslie, SexRatio, SmithFretwell
- `Anthro.PoliticalEconomy`: AuthorityGradient, HonourCulture, Monopoly, RuleLifecycle, Scapegoat
- `Anthro.Power`: Asabiya, Lanchester, ReverseDominance
- `Anthro.Property`: Bourgeois, Inheritance, MarriageRights, Tenure
- `Anthro.Religion`: ClassicalPilots, RulingsAndDrift, UndefinedGood
- `Anthro.SocialStructure`: SecularCycles, StructuralDemographic
- `Anthro.States`: Circumscription, FlatPower, Olson
- `Ethics`: DyadicDeontic, GewirthPGC, GodelOntological, InputOutput, SemanticalEmbedding
- `FortyTwo.Economics`: Arrow, Auctions, BilateralTrade, GibbardSatterthwaite, Lemons, Matching, MatchingIncentives, May, PublicGood, RevenueEquivalence, Ricardo, Welfare
- `FortyTwo.Law.Medicolegal`: Causation
- `Signalling.Games`: ArgmaxUniform, CodeReach, Coordination, CostlySignals, CrawfordSobel, FocalPoints, GrimTrigger, GroupSelection, IndependentReplies, IndirectReciprocity, Lewis, LocalConventions, ManyPlayerReplies, MultiSelection, NetworkReciprocity, NoEquilibrium, PublicGoods, RandomGames, Rubinstein, Selection, StochasticStability

### Spine gaps, cheapest first (87)

Rank: a sibling module in the same folder already uses the spine first, then by shared rare vocabulary with an upstream module (a hint, not a proof of fit).

| # | Module | Sibling on spine | Nearest upstream module (vocabulary) | Shared words |
|---|---|---|---|---|
| 1 | `Anthro.Power.Asabiya` | yes | `Games.Replicator` | antitone, exact, orbit, stays, fixed |
| 2 | `Anthro.SocialStructure.StructuralDemographic` | yes | `Games.Replicator` | orbit, monotone, fixed, periodic |
| 3 | `Signalling.Games.GroupSelection` | yes | `Unification.Anthro.Price` | group, var, within, price |
| 4 | `Signalling.Games.CostlySignals` | yes | `Unification.Signalling.Classical` | separating, spence, honest |
| 5 | `Signalling.Games.GrimTrigger` | yes | `Unification.TimeFromReversibleWhole` | hist, succ, clean |
| 6 | `Anthro.Decisions.ScoringGap` | yes | `Unification.Alignment.Readout` | feasible, maximiser, readout |
| 7 | `Signalling.Games.IndependentReplies` | yes | `Games.Core` | col, pure, set |
| 8 | `Signalling.Games.PublicGoods` | yes | `Unification.AlignmentArrow` | order, all, update |
| 9 | `Anthro.LifeHistory.ForceOfSelection` | yes | `Unification.NeuroMeasure` | split, root |
| 10 | `Anthro.LifeHistory.Grandmother` | yes | `Unification.TimeFromReversibleWhole` | post, extension |
| 11 | `Ethics.GewirthPGC` | yes | `Unification.NeuroMeasure` | mod, non |
| 12 | `Signalling.Games.CrawfordSobel` | yes | `Unification.NeuroMeasure` | bounds, root |
| 13 | `Signalling.Games.FocalPoints` | yes | `Unification.FeedbackBound` | code, delta |
| 14 | `Anthro.LifeHistory.Leslie` | yes | `Unification.NeuroMeasure` | eigenvalue, vec |
| 15 | `Anthro.LifeHistory.SexRatio` | yes | `Unification.Anthro.ErrorManagement` | fraction, half |
| 16 | `Anthro.LifeHistory.SmithFretwell` | yes | `Unification.Anthro.Nested` | parent, optimum |
| 17 | `Signalling.Games.MultiSelection` | yes | `Unification.Anthro.Nested` | anti, set |
| 18 | `Signalling.Games.NetworkReciprocity` | yes | `Unification.Engine.Performativity` | true, false |
| 19 | `Signalling.Games.NoEquilibrium` | yes | `Unification.TimeFromReversibleWhole` | tendsto, update |
| 20 | `Anthro.Power.Lanchester` | yes | `Unification.NeuroMeasure` | invariant, equal |
| 21 | `Signalling.Games.ArgmaxUniform` | yes | `Unification.Anthro.Nested` | subset, set |
| 22 | `Signalling.Games.ManyPlayerReplies` | yes | `Games.Core` | pure, set |
| 23 | `Anthro.Decisions.TakeTheBest` | yes | `Unification.Anthro.Price` | linear |
| 24 | `Anthro.Decisions.TwoResolutions` | yes | `Unification.Anthro.ErrorManagement` | bayes |
| 25 | `Anthro.LifeHistory.EulerLotka` | yes | `Unification.Anthro.Nested` | anti |
| 26 | `Anthro.Power.ReverseDominance` | yes | `Games.Replicator` | stable |
| 27 | `Anthro.SocialStructure.SecularCycles` | yes | `Unification.Anthro.ErrorManagement` | minus |
| 28 | `Signalling.Games.CodeReach` | yes | `Unification.AlignmentArrow` | coord |
| 29 | `Signalling.Games.Coordination` | yes | `Unification.Anthro.Nested` | coordination |
| 30 | `Signalling.Games.IndirectReciprocity` | yes | `Games.RockPaperScissors` | tie |
| 31 | `Signalling.Games.Lewis` | yes | `Unification.Signalling.Classical` | pooling |
| 32 | `Signalling.Games.LocalConventions` | yes | `Unification.Anthro.Nested` | three |
| 33 | `Signalling.Games.RandomGames` | yes | `Unification.Anthro.ErrorManagement` | fraction |
| 34 | `Signalling.Games.Rubinstein` | yes | `Unification.FeedbackBound` | beats |
| 35 | `Signalling.Games.Selection` | yes | `Unification.AlignmentArrow` | coord |
| 36 | `Signalling.Games.StochasticStability` | yes | `Games.RockPaperScissors` | tie |
| 37 | `Anthro.Behaviour.HuntingSignal` | no | `Unification.Signalling.Classical` | single, separating, crossing, free |
| 38 | `FortyTwo.Economics.Matching` | no | `Unification.TimeFromReversibleWhole` | succ, bijective, after, injective |
| 39 | `Anthro.Codes.CodeSubstitution` | no | `Unification.FeedbackBound` | beats, swap, code |
| 40 | `Anthro.Foraging.FoodSharing` | no | `Unification.NeuroMeasure` | shared, split, share |
| 41 | `Anthro.Family.ParentOffspring` | no | `Games.Replicator` | antitone, max, monotone |
| 42 | `Anthro.Family.TriversWillard` | no | `Unification.Anthro.ErrorManagement` | optimal, optimum, threshold |
| 43 | `Anthro.Legibility.TaxCode` | no | `Unification.Alignment.Readout` | coordinate, kept |
| 44 | `Anthro.Property.Tenure` | no | `Unification.Anthro.Nested` | inv, anti |
| 45 | `FortyTwo.Economics.GibbardSatterthwaite` | no | `Unification.Anthro.Price` | comm, linear |
| 46 | `Anthro.Behaviour.Conformist` | no | `Games.Replicator` | orbit, fixed |
| 47 | `Anthro.Codes.HierarchyCodes` | no | `Unification.Anthro.Nested` | size, hierarchy |
| 48 | `Anthro.Codes.Landau` | no | `Unification.Anthro.Nested` | three, count |
| 49 | `Anthro.Codes.MeasuredFlatness` | no | `Unification.Anthro.Nested` | lift, chain |
| 50 | `Anthro.Commons.Ostrom` | no | `Games.Replicator` | gain, max |
| 51 | `Anthro.Commons.Tragedy` | no | `Unification.Anthro.Nested` | exceeds, optimum |
| 52 | `Anthro.Demography.QuantityQuality` | no | `Unification.Anthro.Nested` | anti, optimum |
| 53 | `Anthro.Foraging.IdealFree` | no | `Games.Replicator` | gain, from |
| 54 | `Anthro.Foraging.PreyChoice` | no | `Unification.Anthro.ErrorManagement` | optimal, threshold |
| 55 | `Anthro.Legibility.BigMan` | no | `Unification.Signalling.Classical` | pooling, free |
| 56 | `Anthro.Property.Inheritance` | no | `Unification.Anthro.Nested` | size, count |
| 57 | `Anthro.States.Circumscription` | no | `Unification.TimeFromReversibleWhole` | valid, after |
| 58 | `FortyTwo.Economics.Arrow` | no | `Unification.FeedbackBound` | code, ext |
| 59 | `FortyTwo.Economics.BilateralTrade` | no | `Games.Replicator` | exact, discrete |
| 60 | `Anthro.Property.Bourgeois` | no | `Games.Replicator` | pure, ess |
| 61 | `FortyTwo.Economics.Auctions` | no | `Unification.Engine.Performativity` | dominant, strictly |
| 62 | `Anthro.Behaviour.EmbodiedCapital` | no | `Unification.Anthro.ErrorManagement` | optimal |
| 63 | `Anthro.Behaviour.RiskSensitive` | no | `Games.RockPaperScissors` | tie |
| 64 | `Anthro.Codes.Prestige` | no | `Games.Replicator` | stable |
| 65 | `Anthro.Codes.WinnerLoser` | no | `Unification.NeuroMeasure` | rank |
| 66 | `Anthro.Codes.WinnerLoserRandom` | no | `Games.Replicator` | antitone |
| 67 | `Anthro.Commons.Gini` | no | `Unification.NeuroMeasure` | smul |
| 68 | `Anthro.Culture.Internalisation` | no | `Games.RockPaperScissors` | regime |
| 69 | `Anthro.Culture.Markers` | no | `Unification.Anthro.Price` | without |
| 70 | `Anthro.Culture.Ratchet` | no | `Unification.TimeFromReversibleWhole` | tendsto |
| 71 | `Anthro.Culture.Tasmania` | no | `Unification.FeedbackBound` | delta |
| 72 | `Anthro.Demography.MarriagePayments` | no | `Games.Replicator` | stable |
| 73 | `Anthro.Demography.TimeBudget` | no | `Unification.Alignment.Readout` | feasible |
| 74 | `Anthro.Family.OperationalSexRatio` | no | `Unification.Anthro.ErrorManagement` | more |
| 75 | `Anthro.Family.PolygynyThreshold` | no | `Unification.Anthro.Price` | linear |
| 76 | `Anthro.Foraging.MarginalValue` | no | `Unification.Anthro.ErrorManagement` | optimal |
| 77 | `Anthro.Legibility.ExitVoice` | no | `Games.Replicator` | stays |
| 78 | `Anthro.Property.MarriageRights` | no | `Unification.Signalling.Record` | floor |
| 79 | `Anthro.States.FlatPower` | no | `Games.Replicator` | stable |
| 80 | `Anthro.States.Olson` | no | `Unification.Anthro.ErrorManagement` | optimal |
| 81 | `FortyTwo.Economics.Lemons` | no | `Unification.TimeFromReversibleWhole` | above |
| 82 | `FortyTwo.Economics.MatchingIncentives` | no | `Unification.Alignment.Readout` | reach |
| 83 | `FortyTwo.Economics.May` | no | `Unification.Anthro.ErrorManagement` | more |
| 84 | `FortyTwo.Economics.PublicGood` | no | `Unification.Alignment.Readout` | feasible |
| 85 | `FortyTwo.Economics.RevenueEquivalence` | no | `Unification.Landauer` | second |
| 86 | `FortyTwo.Economics.Ricardo` | no | `Unification.Alignment.Readout` | feasible |
| 87 | `FortyTwo.Economics.Welfare` | no | `Unification.Alignment.Readout` | feasible |

### Shortest import path to the spine (modules that have one)

- `Anthro.Badge`: `Unification.Anthro.ErrorManagement`
- `Anthro.Decisions.ErrorManagementSDT`: `Unification.Anthro.ErrorManagement`
- `Anthro.Decisions.LessIsMore`: `Unification.Anthro.ErrorManagement`
- `Anthro.LifeHistory.DualInheritance`: `Anthro.LifeHistory.Hamilton` → `Unification.Anthro.Price`
- `Anthro.LifeHistory.Hamilton`: `Unification.Anthro.Price`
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
- `Anthro.Power.WarAltruism`: `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
- `Anthro.Religion.ClassicalPilots`: `Anthro.PoliticalEconomy.Tiers` → `Unification.Anthro.Nested`
- `Anthro.Religion.RulingsAndDrift`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.Religion.UndefinedGood`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Anthro.SocialStructure.CulturalGroupSelection`: `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
- `Anthro.SocialStructure.FissionFusion`: `Unification.Anthro.Price`
- `Anthro.SocialStructure.GroupCompetition`: `Unification.Anthro.Price`
- `Anthro.SocialStructure.LayerRatios`: `Anthro.SocialStructure.NestedLayers` → `Unification.Anthro.Nested`
- `Anthro.SocialStructure.NestedLayers`: `Unification.Anthro.Nested`
- `Anthro.SocialStructure.NonlinearCompetition`: `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
- `Anthro.Swarm.CertifiedCompression`: `Unification.Signalling.Classical`
- `Anthro.Swarm.MissionCommand`: `Unification.Anthro.Nested`
- `Anthro.Swarm.Readout`: `Unification.Anthro.ErrorManagement`
- `Anthro.Swarm.Veto`: `Anthro.Badge` → `Unification.Anthro.ErrorManagement`
- `Ethics.FortyTwoBridge`: `Anthro.PoliticalEconomy.RulesAndGood` → `Unification.Alignment.Readout`
- `Signalling.ByResolution`: `Unification.Signalling.Record`
- `Signalling.Games.Commitment`: `Games.Core`
- `Signalling.Games.ESS`: `Games.Replicator`
- `Signalling.Games.Exploitable`: `Games.RockPaperScissors`
- `Signalling.Games.OpaqueCommitment`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.PricedRecord`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.ReplicatorStability`: `Signalling.Games.ESS` → `Games.Replicator`
- `Signalling.Games.SelfForecast`: `Unification.Signalling.SelfOpaque`
- `Signalling.Games.ZeroSumCycles`: `Games.RockPaperScissors`
- `Signalling.PhysicsLinks.Honesty`: `Unification.Landauer`
- `Signalling.Resolution`: `Unification.Landauer`
- `Throughline.Contest`: `Anthro.SocialStructure.NonlinearCompetition` → `Anthro.SocialStructure.GroupCompetition` → `Unification.Anthro.Price`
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
