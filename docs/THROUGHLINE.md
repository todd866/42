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

General lemmas in 42 that do not mention people. Each would move to nine-fourths, and
the 42 statement would then be derived from it. Nothing here edits nine-fourths.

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
| `modules_42` | 227 |
| `modules_42_non_aggregator` | 202 |
| `modules_upstream_reached` | 20 |
| `declarations_42` | 4428 |
| `theorems_42` | 2362 |
| `import_edges` | 527 |
| `use_edges` | 354 |
| `cross_domain_theorem_uses` | 2036 |
| `isolated` | 99 |
| `isolated_without_throughline` | 103 |

### Spine status by domain

`theorem-spine`: a chain of theorem uses (not only definitions) leads to an upstream theorem. `import-spine`: an import chain reaches upstream but no theorem-use chain does. `gap`: no import path to upstream at all. `gap-bridged`: a gap module whose declarations a `Throughline` bridge uses together with upstream theorems; its own imports are unchanged, so it is still counted as a gap.

| Domain | theorem-spine | import-spine | gap | of which gap-bridged |
|---|---|---|---|---|
| anthro | 22 | 12 | 65 | 3 |
| bridge | 5 | 0 | 13 | 0 |
| core | 0 | 0 | 5 | 0 |
| economics | 0 | 0 | 13 | 1 |
| ethics | 0 | 1 | 6 | 0 |
| games | 10 | 1 | 22 | 1 |
| law | 0 | 0 | 4 | 0 |
| literature | 0 | 0 | 23 | 1 |

### Domain-to-domain link matrix

Rows link to columns. A cell counts module pairs joined by an import or by a theorem use (each kind counted once per pair).

| from \ to | anthro | economics | law | games | literature | ethics | bridge | core | 9/4 |
|---|---|---|---|---|---|---|---|---|---|
| anthro | · | 1 | 0 | 8 | 0 | 0 | 5 | 19 | 81 |
| economics | 0 | · | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| law | 0 | 0 | · | 0 | 0 | 0 | 0 | 4 | 0 |
| games | 0 | 0 | 0 | · | 0 | 0 | 0 | 0 | 41 |
| literature | 0 | 37 | 0 | 0 | · | 0 | 6 | 39 | 0 |
| ethics | 2 | 2 | 0 | 0 | 4 | · | 3 | 7 | 1 |
| bridge | 14 | 11 | 0 | 2 | 2 | 0 | · | 31 | 7 |
| core | 0 | 2 | 4 | 0 | 0 | 0 | 6 | · | 0 |

Weakest pairs (no link in either direction): anthro–law, anthro–literature, economics–games, economics–law, economics–upstream-9/4, games–ethics, games–literature, law–bridge, law–ethics, law–games, law–literature, law–upstream-9/4, literature–upstream-9/4.

### Isolated modules (99)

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
- `Anthro.Religion`: ClassicalPilots, RulingsAndDrift
- `Anthro.SocialStructure`: SecularCycles, StructuralDemographic
- `Anthro.States`: Circumscription, FlatPower, Olson
- `Ethics`: DyadicDeontic, GewirthPGC, GodelOntological, InputOutput, SemanticalEmbedding
- `FortyTwo.Economics`: Arrow, Auctions, BilateralTrade, GibbardSatterthwaite, Lemons, Matching, MatchingIncentives, May, PublicGood, RevenueEquivalence, Ricardo, Welfare
- `FortyTwo.Law.Medicolegal`: Causation
- `Signalling.Games`: ArgmaxUniform, CodeReach, Coordination, CostlySignals, CrawfordSobel, FocalPoints, GrimTrigger, GroupSelection, IndependentReplies, IndirectReciprocity, Lewis, LocalConventions, ManyPlayerReplies, MultiSelection, NetworkReciprocity, NoEquilibrium, PublicGoods, RandomGames, Rubinstein, Selection, StochasticStability

### Spine gaps, cheapest first (151)

Every module with no import path to upstream. Rank: already bridged first, then a sibling module in the same folder that imports the spine (an import away), then shared rare vocabulary with an upstream module that 42 already reaches (a hint, not a proof of fit).

| # | Module | Bridged by | Sibling on spine | Nearest upstream module (vocabulary) | Shared words |
|---|---|---|---|---|---|
| 1 | `Signalling.Games.CooperationRules` | `Throughline.Hamilton` | yes | `Games.Replicator` | stable, ess |
| 2 | `FortyTwo.PoliticalEconomy` | `Throughline.Threshold` | no | `Unification.Anthro.ErrorManagement` | bias, dominates, action, error, full, knowledge |
| 3 | `Anthro.Commons.MultiplicativeLuck` | `Throughline.Luck` | no | `Unification.NeuroMeasure` | bounds, share, var |
| 4 | `FortyTwo.Literature.BillyBudd` | `Throughline.Threshold` | no | `Unification.Anthro.ErrorManagement` | act, full, threshold |
| 5 | `Anthro.States.EliteContest` | `Throughline.Contest` | no | `Unification.TimeFromReversibleWhole` | per, tendsto |
| 6 | `Anthro.Legibility.Segmentary` | `Throughline.Segmentary` | no | `Unification.Anthro.Price` | group, level |
| 7 | `Anthro.Power.Asabiya` | — | yes | `Games.Replicator` | antitone, exact, orbit, stays, fixed |
| 8 | `Anthro.SocialStructure.StructuralDemographic` | — | yes | `Games.Replicator` | orbit, fixed, monotone, periodic |
| 9 | `Signalling.Games.GroupSelection` | — | yes | `Unification.Anthro.Price` | group, price, var, within |
| 10 | `Signalling.Games.CostlySignals` | — | yes | `Unification.Signalling.Classical` | honest, separating, spence |
| 11 | `Signalling.Games.GrimTrigger` | — | yes | `Unification.TimeFromReversibleWhole` | clean, hist, succ |
| 12 | `Anthro.Decisions.ScoringGap` | — | yes | `Unification.Alignment.Readout` | feasible, maximiser, readout |
| 13 | `Ethics.DyadicDeontic` | — | yes | `Unification.FeedbackBound` | ideal, abs, ext |
| 14 | `Ethics.SemanticalEmbedding` | — | yes | `Unification.TimeFromReversibleWhole` | valid, equiv, forall |
| 15 | `Signalling.Games.IndependentReplies` | — | yes | `Games.Core` | col, pure, set |
| 16 | `Signalling.Games.PublicGoods` | — | yes | `Unification.AlignmentArrow` | all, order, update |
| 17 | `Anthro.LifeHistory.ForceOfSelection` | — | yes | `Unification.NeuroMeasure` | root, split |
| 18 | `Anthro.LifeHistory.Grandmother` | — | yes | `Unification.TimeFromReversibleWhole` | extension, post |
| 19 | `Ethics.GewirthPGC` | — | yes | `Unification.NeuroMeasure` | mod, non |
| 20 | `Signalling.Games.CrawfordSobel` | — | yes | `Unification.NeuroMeasure` | bounds, root |
| 21 | `Signalling.Games.FocalPoints` | — | yes | `Unification.FeedbackBound` | code, delta |
| 22 | `Anthro.LifeHistory.Leslie` | — | yes | `Unification.NeuroMeasure` | eigenvalue, vec |
| 23 | `Anthro.LifeHistory.SexRatio` | — | yes | `Unification.Anthro.ErrorManagement` | fraction, half |
| 24 | `Anthro.LifeHistory.SmithFretwell` | — | yes | `Unification.Anthro.Nested` | parent, optimum |
| 25 | `Signalling.Games.MultiSelection` | — | yes | `Unification.Anthro.Nested` | anti, set |
| 26 | `Signalling.Games.NetworkReciprocity` | — | yes | `Unification.Engine.Performativity` | true, false |
| 27 | `Signalling.Games.NoEquilibrium` | — | yes | `Unification.TimeFromReversibleWhole` | tendsto, update |
| 28 | `Anthro.Power.Lanchester` | — | yes | `Unification.NeuroMeasure` | equal, invariant |
| 29 | `Ethics.InputOutput` | — | yes | `Unification.Engine.Performativity` | strictly, system |
| 30 | `Signalling.Games.ArgmaxUniform` | — | yes | `Unification.Anthro.Nested` | set, subset |
| 31 | `Signalling.Games.ManyPlayerReplies` | — | yes | `Games.Core` | pure, set |
| 32 | `Anthro.Decisions.TakeTheBest` | — | yes | `Unification.Anthro.Price` | linear |
| 33 | `Anthro.Decisions.TwoResolutions` | — | yes | `Unification.Anthro.ErrorManagement` | bayes |
| 34 | `Anthro.LifeHistory.EulerLotka` | — | yes | `Unification.Anthro.Nested` | anti |
| 35 | `Anthro.Power.ReverseDominance` | — | yes | `Games.Replicator` | stable |
| 36 | `Anthro.SocialStructure.SecularCycles` | — | yes | `Unification.Anthro.ErrorManagement` | minus |
| 37 | `Signalling.Games.CodeReach` | — | yes | `Unification.AlignmentArrow` | coord |
| 38 | `Signalling.Games.Coordination` | — | yes | `Unification.Anthro.Nested` | coordination |
| 39 | `Signalling.Games.IndirectReciprocity` | — | yes | `Games.RockPaperScissors` | tie |
| 40 | `Signalling.Games.Lewis` | — | yes | `Unification.Signalling.Classical` | pooling |
| 41 | `Signalling.Games.LocalConventions` | — | yes | `Unification.Anthro.Nested` | three |
| 42 | `Signalling.Games.RandomGames` | — | yes | `Unification.Anthro.ErrorManagement` | fraction |
| 43 | `Signalling.Games.Rubinstein` | — | yes | `Unification.FeedbackBound` | beats |
| 44 | `Signalling.Games.Selection` | — | yes | `Unification.AlignmentArrow` | coord |
| 45 | `Signalling.Games.StochasticStability` | — | yes | `Games.RockPaperScissors` | tie |
| 46 | `Ethics.GodelOntological` | — | yes | — |  |
| 47 | `FortyTwo.Primitives` | — | no | `Unification.Alignment.Readout` | behaviours, claim, coordinate, dropped, future, futures |
| 48 | `FortyTwo.Bridge.Historiography` | — | no | `Unification.Engine.Performativity` | engine, incompatible, publication, true, underdetermines, both |
| 49 | `FortyTwo.Bridge.Immune` | — | no | `Unification.NeuroMeasure` | active, complex, dimension, empirical, trace, under |
| 50 | `FortyTwo.Bridge.Quantum` | — | no | `Unification.NeuroMeasure` | apply, rank, empirical, matrix, real |
| 51 | `FortyTwo.Corpus` | — | no | `Unification.FeedbackBound` | code, yet, free, readout, work |
| 52 | `FortyTwo.GraeberWengrow.DawnOfEverything` | — | no | `Unification.NeuroMeasure` | apply, space, empirical, trace, under |
| 53 | `FortyTwo.Guardrails` | — | no | `Games.Replicator` | exact, gain, fixed, monotone, subset |
| 54 | `Anthro.Behaviour.HuntingSignal` | — | no | `Unification.Signalling.Classical` | crossing, separating, single, free |
| 55 | `FortyTwo.Alignment.Disclosure` | — | no | `Unification.FeedbackBound` | code, outcome, readout, strictly |
| 56 | `FortyTwo.Economics.Matching` | — | no | `Unification.TimeFromReversibleWhole` | bijective, succ, after, injective |
| 57 | `Anthro.Codes.CodeSubstitution` | — | no | `Unification.FeedbackBound` | beats, code, swap |
| 58 | `Anthro.Foraging.FoodSharing` | — | no | `Unification.NeuroMeasure` | share, shared, split |
| 59 | `FortyTwo.Bridge.Ageing` | — | no | `Unification.TimeFromReversibleWhole` | merges, sided, misses |
| 60 | `FortyTwo.Catalogue.OpaqueTrials` | — | no | `Unification.Alignment.Readout` | conjecture, projection, readout |
| 61 | `FortyTwo.DebtOverride` | — | no | `Unification.Anthro.ErrorManagement` | dominates, optimal, optimum |
| 62 | `FortyTwo.GraeberWengrow.Debt` | — | no | `Unification.Anthro.ErrorManagement` | negative, positive, full |
| 63 | `FortyTwo.GraeberWengrow.OnKings` | — | no | `Unification.FeedbackBound` | code, swap, strictly |
| 64 | `FortyTwo.Literature.Bacchae` | — | no | `Unification.Alignment.Readout` | conjecture, target, readout |
| 65 | `FortyTwo.Literature.CrossWork` | — | no | `Unification.Alignment.Readout` | conjecture, projection, readout |
| 66 | `Anthro.Family.ParentOffspring` | — | no | `Games.Replicator` | antitone, max, monotone |
| 67 | `Anthro.Family.TriversWillard` | — | no | `Unification.Anthro.ErrorManagement` | optimal, optimum, threshold |
| 68 | `FortyTwo.Catalogue.LiteratureBatch2Trials` | — | no | `Unification.FeedbackBound` | code, readout, work |
| 69 | `FortyTwo.Catalogue.TraditionsBatch2Trials` | — | no | `Unification.FeedbackBound` | code, readout, work |
| 70 | `FortyTwo.Traditions.CrossTradition` | — | no | `Unification.Anthro.ErrorManagement` | dominates, full, under |
| 71 | `Anthro.Legibility.TaxCode` | — | no | `Unification.Alignment.Readout` | coordinate, kept |
| 72 | `Anthro.Property.Tenure` | — | no | `Unification.Anthro.Nested` | anti, inv |
| 73 | `FortyTwo.Bridge.Aviation` | — | no | `Games.Replicator` | exact, gain |
| 74 | `FortyTwo.Economics.GibbardSatterthwaite` | — | no | `Unification.Anthro.Price` | comm, linear |
| 75 | `FortyTwo.GraeberWengrow.AnarchistAnthropology` | — | no | `Unification.Alignment.Readout` | feasible, status |
| 76 | `FortyTwo.Law.Medicolegal.ConsentCode` | — | no | `Unification.FeedbackBound` | code, outcome |
| 77 | `FortyTwo.Literature.DonQuixote` | — | no | `Unification.FeedbackBound` | beats, code |
| 78 | `FortyTwo.Literature.GulliversTravels` | — | no | `Unification.Alignment.Readout` | conjecture, projection |
| 79 | `FortyTwo.Literature.OedipusRex` | — | no | `Unification.TimeFromReversibleWhole` | clean, merges |
| 80 | `FortyTwo.Literature.Oresteia` | — | no | `Unification.TimeFromReversibleWhole` | erased, lower |
| 81 | `Anthro.Behaviour.Conformist` | — | no | `Games.Replicator` | orbit, fixed |
| 82 | `Anthro.Codes.HierarchyCodes` | — | no | `Unification.Anthro.Nested` | size, hierarchy |
| 83 | `Anthro.Codes.Landau` | — | no | `Unification.Anthro.Nested` | three, count |
| 84 | `Anthro.Codes.MeasuredFlatness` | — | no | `Unification.Anthro.Nested` | lift, chain |
| 85 | `Anthro.Commons.Ostrom` | — | no | `Games.Replicator` | gain, max |
| 86 | `Anthro.Commons.Tragedy` | — | no | `Unification.Anthro.Nested` | exceeds, optimum |
| 87 | `Anthro.Demography.QuantityQuality` | — | no | `Unification.Anthro.Nested` | anti, optimum |
| 88 | `Anthro.Foraging.IdealFree` | — | no | `Games.Replicator` | gain, from |
| 89 | `Anthro.Foraging.PreyChoice` | — | no | `Unification.Anthro.ErrorManagement` | optimal, threshold |
| 90 | `Anthro.Legibility.BigMan` | — | no | `Unification.Signalling.Classical` | pooling, free |
| 91 | `Anthro.Property.Inheritance` | — | no | `Unification.Anthro.Nested` | size, count |
| 92 | `Anthro.States.Circumscription` | — | no | `Unification.TimeFromReversibleWhole` | valid, after |
| 93 | `FortyTwo.Bridge.Ethics` | — | no | `Unification.Alignment.Readout` | status, readout |
| 94 | `FortyTwo.Bridge.Functor` | — | no | `Unification.Anthro.Nested` | four, optimum |
| 95 | `FortyTwo.Catalogue.Matcher` | — | no | `Unification.FeedbackBound` | outcome, work |
| 96 | `FortyTwo.Catalogue.Structures` | — | no | `Unification.Alignment.Readout` | projection, readout |
| 97 | `FortyTwo.Economics.Arrow` | — | no | `Unification.FeedbackBound` | code, ext |
| 98 | `FortyTwo.Economics.BilateralTrade` | — | no | `Games.Replicator` | exact, discrete |
| 99 | `FortyTwo.GraeberWengrow.Synthesis` | — | no | `Unification.Anthro.Nested` | four, hierarchy |
| 100 | `FortyTwo.GraeberWengrow.UtopiaOfRules` | — | no | `Unification.Anthro.Nested` | branching, empirical |
| 101 | `FortyTwo.GraeberWengrow.ValueTheory` | — | no | `Unification.Alignment.Readout` | status, readout |
| 102 | `FortyTwo.Law.Medicolegal.Causation` | — | no | `Unification.Alignment.Readout` | claim, monotone |
| 103 | `FortyTwo.Literature.BhagavadGita` | — | no | `Unification.FeedbackBound` | code, strictly |
| 104 | `FortyTwo.Literature.DerProcess` | — | no | `Unification.FeedbackBound` | code, strictly |
| 105 | `FortyTwo.Literature.NjalsSaga` | — | no | `Unification.Anthro.Price` | without, high |
| 106 | `Anthro.Property.Bourgeois` | — | no | `Games.Replicator` | ess, pure |
| 107 | `FortyTwo.Economics.Auctions` | — | no | `Unification.Engine.Performativity` | dominant, strictly |
| 108 | `FortyTwo.GraeberWengrow.BullshitJobs` | — | no | `Unification.NeuroMeasure` | empirical, real |
| 109 | `FortyTwo.GraeberWengrow.WengrowMonsters` | — | no | `Unification.Engine.Performativity` | strictly, system |
| 110 | `FortyTwo.Literature.MerchantOfVenice` | — | no | `Unification.Anthro.ErrorManagement` | optimum, under |
| 111 | `Anthro.Behaviour.EmbodiedCapital` | — | no | `Unification.Anthro.ErrorManagement` | optimal |
| 112 | `Anthro.Behaviour.RiskSensitive` | — | no | `Games.RockPaperScissors` | tie |
| 113 | `Anthro.Codes.Prestige` | — | no | `Games.Replicator` | stable |
| 114 | `Anthro.Codes.WinnerLoser` | — | no | `Unification.NeuroMeasure` | rank |
| 115 | `Anthro.Codes.WinnerLoserRandom` | — | no | `Games.Replicator` | antitone |
| 116 | `Anthro.Commons.Gini` | — | no | `Unification.NeuroMeasure` | smul |
| 117 | `Anthro.Culture.Internalisation` | — | no | `Games.RockPaperScissors` | regime |
| 118 | `Anthro.Culture.Markers` | — | no | `Unification.Anthro.Price` | without |
| 119 | `Anthro.Culture.Ratchet` | — | no | `Unification.TimeFromReversibleWhole` | tendsto |
| 120 | `Anthro.Culture.Tasmania` | — | no | `Unification.FeedbackBound` | delta |
| 121 | `Anthro.Demography.MarriagePayments` | — | no | `Games.Replicator` | stable |
| 122 | `Anthro.Demography.TimeBudget` | — | no | `Unification.Alignment.Readout` | feasible |
| 123 | `Anthro.Family.OperationalSexRatio` | — | no | `Unification.Anthro.ErrorManagement` | more |
| 124 | `Anthro.Family.PolygynyThreshold` | — | no | `Unification.Anthro.Price` | linear |
| 125 | `Anthro.Foraging.MarginalValue` | — | no | `Unification.Anthro.ErrorManagement` | optimal |
| 126 | `Anthro.Legibility.ExitVoice` | — | no | `Games.Replicator` | stays |
| 127 | `Anthro.Property.MarriageRights` | — | no | `Unification.Signalling.Record` | floor |
| 128 | `Anthro.States.FlatPower` | — | no | `Games.Replicator` | stable |
| 129 | `Anthro.States.Olson` | — | no | `Unification.Anthro.ErrorManagement` | optimal |
| 130 | `FortyTwo.Bridge.Schema` | — | no | `Unification.TimeFromReversibleWhole` | post |
| 131 | `FortyTwo.Economics.Lemons` | — | no | `Unification.TimeFromReversibleWhole` | above |
| 132 | `FortyTwo.Economics.MatchingIncentives` | — | no | `Unification.Alignment.Readout` | reach |
| 133 | `FortyTwo.Economics.May` | — | no | `Unification.Anthro.ErrorManagement` | more |
| 134 | `FortyTwo.Economics.PublicGood` | — | no | `Unification.Alignment.Readout` | feasible |
| 135 | `FortyTwo.Economics.RevenueEquivalence` | — | no | `Unification.Landauer` | second |
| 136 | `FortyTwo.Economics.Ricardo` | — | no | `Unification.Alignment.Readout` | feasible |
| 137 | `FortyTwo.Economics.Welfare` | — | no | `Unification.Alignment.Readout` | feasible |
| 138 | `FortyTwo.Law.GuardrailBridge` | — | no | `Unification.Anthro.ErrorManagement` | dominates |
| 139 | `FortyTwo.Law.Medicolegal.Consent` | — | no | `Unification.TimeFromReversibleWhole` | univ |
| 140 | `FortyTwo.Literature.Antigone` | — | no | `Unification.Alignment.Readout` | conjecture |
| 141 | `FortyTwo.Literature.BleakHouse` | — | no | `Unification.Alignment.Readout` | conjecture |
| 142 | `FortyTwo.Literature.Frankenstein` | — | no | `Unification.Alignment.Readout` | conjecture |
| 143 | `FortyTwo.Literature.GrandInquisitor` | — | no | `Unification.Alignment.Readout` | conjecture |
| 144 | `FortyTwo.Literature.HeartOfDarkness` | — | no | `Unification.Alignment.Readout` | conjecture |
| 145 | `FortyTwo.Literature.Iliad` | — | no | `Unification.Alignment.Readout` | conjecture |
| 146 | `FortyTwo.Literature.Inferno` | — | no | `Unification.Alignment.Readout` | conjecture |
| 147 | `FortyTwo.Literature.IvanIlyich` | — | no | `Unification.Alignment.Readout` | conjecture |
| 148 | `FortyTwo.Literature.LesMiserables` | — | no | `Unification.Alignment.Readout` | conjecture |
| 149 | `FortyTwo.Literature.MeasureForMeasure` | — | no | `Unification.Alignment.Readout` | conjecture |
| 150 | `FortyTwo.Literature.ParadiseLost` | — | no | `Unification.Alignment.Readout` | conjecture |
| 151 | `FortyTwo.Literature.ThePrince` | — | no | `Games.RockPaperScissors` | regime |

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
