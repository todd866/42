# Game theory of signalling and stability (`Signalling.Games.*`)

Lean library: `lean/Signalling/Games/`, aggregator `lean/Signalling/Games.lean`, namespace
`Unification.Signalling.GameTheory.*`. It builds on the upstream `Games` library from
`nine-fourths` (`Games.Core`: mixed strategies, symmetric games, symmetric Nash; `Games.Replicator`:
`IsESS`, `ReplicatorTrajectory`, `ess_invasion_barrier`) and on
`Unification.Signalling.SelfOpaque`.

Classical results that are re-proved here are labelled BRIDGE. The author's reading (high-dimensional individuals who see only
low-dimensional records of each other) is attached only where a theorem carries it; elsewhere it
is labelled THESIS.

Labels: PROVED (the Lean statement is the claim) / PROVED-WEAKER (what is missing is stated) /
CONDITIONAL (premises listed) / DEFINITION / ILLUSTRATION / NAMED PREMISE / THESIS / BRIDGE (a
classical published result, re-proved here and stated faithfully; source in the section header).

Every module ends in `#print axioms` lines for its main declarations; each of those depends only
on `propext`, `Classical.choice` and `Quot.sound`. The aggregator and its seven modules
(eight entries) are registered in the per-module audit list of `lean/FortyTwoAudit.lean`.
Labels: BRIDGE (a classical result, stated faithfully and re-proved in Lean in the model
stated) / PROVED (a new statement; the Lean statement is the claim) / PROVED-WEAKER (what is missing is stated) /
CONDITIONAL (premises listed) / DEFINITION / ILLUSTRATION / NAMED PREMISE / THESIS.

Every module ends in `#print axioms` lines for its main declarations; each of those depends only
on `propext`, `Classical.choice` and `Quot.sound`. Every module is listed in `exportedModules` in `lean/FortyTwoAudit.lean`.

## 1. Evolutionary stability (`Signalling.Games.ESS`)

Sources: J. Maynard Smith & G. R. Price, *The logic of animal conflict*, Nature 246 (1973), 15–18
[verify: exact form of the two ESS conditions there]; J. Maynard Smith, *Evolution and the Theory
of Games*, Cambridge University Press (1982), Hawk–Dove [verify: chapter]; J. W. Weibull,
*Evolutionary Game Theory*, MIT Press (1995), equivalence of the two definitions [verify:
proposition number].

| Declaration | Statement in words | Label |
|---|---|---|
| `Games.Replicator.IsESS` (upstream) | ESS in two-condition form: symmetric Nash, plus `u(x,x) < u(x*,x)` for every distinct alternative best reply `x`. | DEFINITION |
| `IsESS.nash` (upstream field) | "Every ESS is Nash" in the two-condition form: a projection of the Nash field. The substantive form of the claim is `isUninvadable_isSymmetricNash` together with `isESS_iff_isUninvadable`. | DEFINITION |
| `IsUninvadable` | Population definition: against every distinct mutant `y` there is a barrier `ε₀ > 0` such that for all shares `ε ∈ (0, ε₀)`, the resident earns strictly more than `y` in the population `(1-ε)x* + εy`. | DEFINITION |
| `expectedPayoff_convexMix` | Payoff against a post-entry population is affine in the mutant share. | PROVED |
| `isUninvadable_isSymmetricNash` | Every uninvadable strategy is a symmetric Nash equilibrium (derived from the barrier, not assumed). | BRIDGE |
| `isESS_iff_isUninvadable` | The two-condition ESS and the population definition are equivalent. (The forward direction is upstream `ess_invasion_barrier`.) | BRIDGE |
| `notESS_of_alternative_best_reply` | A symmetric Nash strategy is not an ESS if a distinct alternative best reply does at least as well against itself as the resident does against it. | BRIDGE |
| `notESS_of_alternative_best_reply` | A symmetric Nash strategy is not an ESS if a distinct alternative best reply does at least as well against itself as the resident does against it. | PROVED |
| `weakGame` | The symmetric game with payoffs `[[0,0],[0,1]]`. | DEFINITION |
| `nash_not_ess` | The converse (Nash ⇒ ESS) fails: in `weakGame` the first pure strategy is a symmetric Nash equilibrium and not an ESS. (Upstream `cyclicRPS_divergent_not_isESS` with `cyclicRPS_center_isSymmetricNash` gives a second, interior example.) | PROVED |
| `hawkDove V C` | Hawk–Dove: two individuals contest a resource of value `V`; two Hawks split it and risk injury cost `C`. Payoffs `(V-C)/2, V; 0, V/2`. | DEFINITION |
| `mixedHawk V C` | Play Hawk with probability `V/C`. | DEFINITION |
| `hawkDove_gap` | `u(p,q) - u(r,q) = (p_H - r_H)(V - q_H C)/2`. | PROVED |
| `hawkDove_isESS` | For `0 < V < C`, `mixedHawk V C` is an ESS. | BRIDGE |
| `hawkDove_isSymmetricNash_iff` | For `0 < V < C`, the only symmetric Nash equilibrium is `mixedHawk V C`. | BRIDGE |
| `hawkDove_isESS_iff` | For `0 < V < C`, Hawk–Dove has exactly one ESS, `mixedHawk V C`. | BRIDGE |

## 2. Lewis signalling games (`Signalling.Games.Lewis`)

Sources: D. Lewis, *Convention: A Philosophical Study*, Harvard University Press (1969);
B. Skyrms, *Signals: Evolution, Learning, and Information*, Oxford University Press (2010)
[verify: the strict-Nash characterisation as stated there]; K. Wärneryd, *Cheap talk,
coordination, and evolutionary stability*, Games and Economic Behavior 5 (1993), 532–546 [verify].

`n` states (prior with full support), `n` signals, `n` acts; both individuals receive 1 when the
act matches the state. Profiles are pure. A strict Nash equilibrium in mixed strategies is
necessarily pure, and for pure profiles strictness against pure and against mixed deviations
coincide; that standard reduction is not formalised.

| Declaration | Statement in words | Label |
|---|---|---|
| `payoff`, `IsSignallingSystem`, `IsNash`, `IsStrictNash` | Common payoff `∑ p(s)[g(f s) = s]`; signalling system `g ∘ f = id`; Nash and strict Nash for pure profiles. | DEFINITION |
| `payoff_signalling`, `payoff_lt_total` | A signalling system earns the full prior mass; a profile that misses a state earns strictly less. | PROVED |
| `isStrictNash_iff_isSignallingSystem` | With a full-support prior, a pure profile is a strict Nash equilibrium iff it is a signalling system. | BRIDGE |
| `pooling_nash_not_strict` | For `n ≥ 2` with the uniform prior, "always send signal 0, always take act 0" is a Nash equilibrium that is not a signalling system (so not strict). | ILLUSTRATION |

## 3. Crawford–Sobel, uniform-quadratic case (`Signalling.Games.CrawfordSobel`)

Source: V. P. Crawford & J. Sobel, *Strategic information transmission*, Econometrica 50 (1982),
1431–1451, the uniform-quadratic example [verify: section number] and the formula
`N(b) = ⌈-1/2 + (1/2)(1 + 2/b)^{1/2}⌉` [verify: exact form in the source]. The condition was derived in Lean from boundary indifference, not
recalled: `2N(N-1)b < 1`.

State `θ ~ U[0,1]`; receiver loss `(y-θ)²`; sender loss `(y-θ-b)²`, bias `b > 0`.

| Declaration | Statement in words | Label |
|---|---|---|
| `mid`, `IsPartitionEq b N a` | Boundaries `0 = a₀ < … < a_N = 1`; receiver answers interval `i` with its midpoint; every type in interval `i` weakly prefers the action of `i` to that of every other interval. | DEFINITION |
| `integral_sq_loss`, `receiver_midpoint_optimal` | On `[l, r]`, `∫(y-θ)² = ∫(m-θ)² + (r-l)(y-m)²`: the midpoint is the receiver's unique best reply. | PROVED |
| `integral_sq_loss`, `receiver_midpoint_optimal` | On `[l, r]`, `∫(y-θ)² = ∫(m-θ)² + (r-l)(y-m)²`: the midpoint is the receiver's unique best reply. | BRIDGE |
| `boundary_arbitrage` | At an interior boundary the boundary type is indifferent, which forces `a_{k+2} - a_{k+1} = a_{k+1} - a_k + 4b`. | BRIDGE |
| `boundary_closed_form` | `a_k = k a₁ + 2k(k-1)b` for `k ≤ N`. | BRIDGE |
| `partitionEq_condition` | A partition equilibrium with `N ≥ 1` intervals forces `2N(N-1)b < 1`. | BRIDGE |
| `bounds`, `bounds_isPartitionEq` | If `2N(N-1)b < 1`, explicit boundaries form a partition equilibrium with `N` intervals (sender optimality checked for every type, not only boundary types). | BRIDGE |
| `partitionEq_exists_iff` | For `b > 0`, `N ≥ 1`: a partition equilibrium with `N` intervals exists iff `2N(N-1)b < 1`. | BRIDGE |
| `feasible_iff_lt_root` | `2N(N-1)b < 1 ↔ N < (1 + √(1 + 2/b))/2`. | PROVED |
| `maxIntervals b` | `⌈(√(1 + 2/b) - 1)/2⌉₊`, the source's `N(b)` [verify]. | DEFINITION |
| `partitionEq_exists_iff_le_max` | The feasible `N ≥ 1` are exactly `N ≤ maxIntervals b`. | BRIDGE |
| `one_le_maxIntervals`, `maxIntervals_antitone` | At least one interval is always feasible; a larger bias never permits more intervals. | BRIDGE |
| (not formalised, not used) | Crawford–Sobel Theorem 1 [verify]: every equilibrium is partitional. The theorems above quantify over partition profiles, so they do not depend on it. | NAMED PREMISE |
| (reading) | The message space the bias permits is a finite record of a richer state; its resolution is set by the conflict of interest, not by the size of the state space. | THESIS |

## 4. Repeated prisoner's dilemma (`Signalling.Games.GrimTrigger`)

Sources: J. W. Friedman, *A non-cooperative equilibrium for supergames*, Review of Economic
Studies 38 (1971), 1–12 [verify]; R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984)
[verify].

Strategies are arbitrary maps from finite histories to actions; subgames are indexed by
histories. Strategies and deviations are pure (deterministic); behaviour strategies are not
formalised. Payoffs `S < P < R < T`, discount `0 ≤ δ < 1`. The proof does not assume the
one-shot deviation principle.

| Declaration | Statement in words | Label |
|---|---|---|
| `disc`, `Act`, `u`, `Hist`, `Strat`, `Clean`, `grim`, `hist`, `play`, `V₀`, `V₁`, `IsSPE` | Discounted sums; stage game; histories; strategies; grim trigger; continuation path and payoffs; subgame perfection (after every history, no individual gains by any strategy switch). | DEFINITION |
| `disc_split`, `disc_mono`, `disc_const` | Discounted-sum algebra. | PROVED |
| `first_defection_bound` | A path paying `R` before period `k`, `T` at `k` and at most `P` after is worth at most `R/(1-δ)` when `T - R ≤ δ(T - P)`. | PROVED |
| `grim_value` | Grim against grim pays `R/(1-δ)` after a clean history and `P/(1-δ)` after a dirty one. | PROVED |
| `no_profitable_deviation₀` | If `T - R ≤ δ(T - P)` and `S ≤ P`, no strategy of individual 0 beats grim trigger against grim trigger after any history. | BRIDGE |
| `alwaysDefect_value` | "Always defect" against grim from the empty history earns `T + δP/(1-δ)`. | PROVED |
| `swapH`, `hist_swap`, `V₁_eq_V₀_swap` | Individual 1's deviation problem is individual 0's in the mirrored record. | PROVED |
| `grim_isSPE_iff` | Grim trigger against grim trigger is a subgame-perfect equilibrium iff `(T - R)/(T - P) ≤ δ`. | BRIDGE |

## 5. Replicator dynamics (`Signalling.Games.ReplicatorStability`)

Sources: P. D. Taylor & L. B. Jonker, *Evolutionary stable strategies and game dynamics*,
Math. Biosci. 40 (1978), 145–156; J. Hofbauer & K. Sigmund, *Evolutionary Games and Population
Dynamics*, Cambridge University Press (1998) [verify: the folk theorem chapter].

Upstream `ReplicatorTrajectory` is an interior solution of the replicator equation given as data;
upstream does not prove that solutions exist from every interior point, and neither does this
file. The stability theorem quantifies over the trajectories that exist. Non-vacuity is shown for
one game only: `strictNash_hypothesis_met` gives, for every `η > 0`, a trajectory of
`constantAdvantage` starting within `η` of the strict equilibrium.

| Declaration | Statement in words | Label |
|---|---|---|
| `IsRestPoint` | The replicator field vanishes at `x`. | DEFINITION |
| `isSymmetricNash_restPoint` | Every symmetric Nash equilibrium is a rest point. | BRIDGE |
| `pure_restPoint` | Every pure strategy is a rest point. | BRIDGE |
| `hawk_restPoint_not_nash` | The converse fails: in Hawk–Dove with `0 < V < C`, pure Hawk is a rest point and not Nash. | PROVED |
| `interior_restPoint_isSymmetricNash` | An interior rest point is a symmetric Nash equilibrium. | BRIDGE |
| `replicatorRHS_one_fin2` | Two strategies: `ẏ = y(1-y)(-(1-y)a + y d)` with `a = A₀₀ - A₁₀`, `d = A₁₁ - A₀₁`. | PROVED |
| `strictNash_asymptoticallyStable` | Two strategies, strategy 0 a strict Nash equilibrium (`A₁₀ < A₀₀`): for every `ε > 0` there is `η > 0` such that every interior trajectory with `x₁(0) < η` keeps `x₁(t) < ε` for all `t ≥ 0`, and `x₁(t) → 0`. (Two-strategy case only.) | BRIDGE |
| `constantAdvantage`, `logistic`, `logisticTrajectory` | The game in which strategy 0 earns 1 and strategy 1 earns 0, and its closed-form interior trajectory `x₁(t) = 1/(1 + eᵗ)`. | ILLUSTRATION |
| `logistic_hasDerivAt` | `y(t) = 1/(1+eᵗ)` satisfies `ẏ = -y(1-y)`. | PROVED |
| `shiftTrajectory` | The time shift of a replicator trajectory, packaged as a replicator trajectory (a construction, not a proposition). | DEFINITION |
| `strictNash_hypothesis_met` | `constantAdvantage` meets the strict-Nash hypothesis, and for every `η > 0` it has an interior trajectory with `x₁(0) < η`: the stability theorem is not vacuous for this game. | PROVED |
| `logistic_converges` | That game meets the strict-Nash hypothesis, and along the logistic trajectory `x₁(t) → 0`. | ILLUSTRATION |

Not formalised: strict Nash ⇒ asymptotically stable for `n` strategies; existence of replicator
solutions for a general game.

## 6. Rubinstein alternating-offers bargaining (`Signalling.Games.Rubinstein`)

Sources: A. Rubinstein, *Perfect equilibrium in a bargaining model*, Econometrica 50 (1982),
97–109; A. Shaked & J. Sutton, *Involuntary unemployment as a perfect equilibrium in a bargaining
model*, Econometrica 52 (1984), 1351–1364 [verify: the sup/inf argument].

Rubinstein's theorem (the SPE is unique, with first-proposer share `(1-δ₂)/(1-δ₁δ₂)`) is **not**
proved here. What is proved is the stationary characterisation, and the algebraic squeeze that
completes the Shaked–Sutton proof once its four inequalities are granted.

| Declaration | Statement in words | Label |
|---|---|---|
| `Stationary`, `IsStationaryEq` | A stationary profile (proposals `xᵢ`, thresholds `rᵢ`) and its one-shot conditions with immediate agreement: `rᵢ = δᵢ xᵢ`, `x₁ = 1 - r₂`, `x₂ = 1 - r₁`. | DEFINITION |
| `share₁`, `share₂` | `(1-δ₂)/(1-δ₁δ₂)` and `(1-δ₁)/(1-δ₁δ₂)`. | DEFINITION |
| `isStationaryEq_iff` | The one-shot conditions hold iff the proposals are the Rubinstein shares and the thresholds their discounted values. Missing: uniqueness beyond stationary profiles, and the derivation of the conditions from the game tree. | PROVED-WEAKER |
| `rubinstein_exists` | The Rubinstein shares satisfy the stationary conditions. | BRIDGE |
| `symmetric_share` | With common `δ < 1`, every profile satisfying the stationary conditions gives the first proposer `1/(1+δ) > 1/2`. Missing: the same for all SPE. | PROVED-WEAKER |
| `agreement_beats_delay` | At the Rubinstein shares, `δ₁(1 - x₂) ≤ x₁` and `δ₂(1 - x₁) ≤ x₂`. (Reading this as a preference for agreement over delay needs the game tree.) | PROVED |
| `shakedSutton_squeeze` | If `m₁ ≤ M₁`, `m₂ ≤ M₂` satisfy `m₁ ≥ 1 - δ₂M₂`, `M₁ ≤ 1 - δ₂m₂`, `m₂ ≥ 1 - δ₁M₁`, `M₂ ≤ 1 - δ₁m₁`, all four equal the Rubinstein shares. | CONDITIONAL |
| (premise, not formalised) | The four Shaked–Sutton inequalities for the sup and inf of SPE proposer payoffs. | NAMED PREMISE |

## 7. Author's thesis, the part a theorem carries: cheap talk is capped by the self-forecast (`Signalling.Games.SelfForecast`)

Source for the classical inequalities: T. M. Cover & J. A. Thomas, *Elements of Information
Theory*, 2nd ed., Wiley (2006), log-sum inequality and data-processing inequality [verify: theorem
numbers]. Builds on upstream `Unification.Signalling.SelfOpaque` (deterministic case
`cheapTalk_le_selfKnowledge`, opaque case `opaque_channel_cheapTalk`, temptation/cost model
`chosen`).

A high-dimensional sender has no fixed future type to reveal; it has a forecast of that type, a
joint law of (future type, present forecast). Cheap talk reads only the forecast. A costly signal is
a recorded, priced change to the sender's own future payoffs, so the future type is downstream of
it.

| Declaration | Statement in words | Label |
|---|---|---|
| `log_sum_le` | Log-sum inequality, from convexity of `t log t`. | BRIDGE |
| `compose` | Joint law of (future type, message) when the message is drawn from a kernel on the forecast. | DEFINITION |
| `fstMarginal_compose`, `sndMarginal_compose` | Its marginals. | PROVED |
| `cheapTalk_le_forecast` | Data processing: for every joint law of (future type, forecast) and every randomised message kernel on the forecast, `I(A; M) ≤ I(A; ι)`. | BRIDGE |
| `cheapTalk_le_selfForecast` | A sender whose forecast is a stochastic self-channel cannot transmit more about its future type through any cheap talk than the forecast contains. (Generalises upstream's deterministic `cheapTalk_le_selfKnowledge`.) | PROVED |
| `opaque_forecast_cheapTalk_silent` | With a fully opaque forecast, every randomised cheap-talk message is independent of the future type. | PROVED |
| `bondLaw T c` | Circumstance (calm/tempted) and bond decision are independent fair draws (the sender cannot condition on a circumstance it has not met); the action is upstream `chosen` with the bond `c` priced in. | DEFINITION |
| `costly_signal_informative` | For `0 < T ≤ c`, the posted bond and the later action have strictly positive mutual information. | PROVED |
| `cheap_signal_silent` | The same draw sent without pricing it in (`c = 0`) is independent of the action. | PROVED |
| `commitment_beats_forecast_cap` | For one action (the action law of `bondLaw T c`): an opaque forecast has `I(A; ι) = 0`, every randomised cheap-talk message read off it has `I(A; M) = 0`, and the priced bond has `I(A; bond) > 0`. | PROVED |
| (reading) | Honest signalling between high-dimensional individuals works through commitments that change what the sender will do, not through reports of what it knows about itself. | THESIS |

## 8. Zero-sum cycles: a conserved quantity and no convergence (`Signalling.Games.ZeroSumCycles`)

Source: J. Hofbauer & K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge
University Press (1998) [verify: section]. Upstream already proves, for zero-sum rock–paper–scissors,
that `D(x* ‖ x(t))` and the product `x₀x₁x₂` are conserved (`zeroSumRPS_klDiv_conserved`,
`zeroSumRPS_product_conserved`). This section proves the general statement and the
non-convergence corollary. Existence of global interior solutions is not formalised; the theorems
hold for every solution that exists.

| Declaration | Statement in words | Label |
|---|---|---|
| `IsZeroSum` | A symmetric game whose payoff matrix is antisymmetric. | DEFINITION |
| `expectedPayoff_antisymm`, `expectedPayoff_self_zero` | `u(p,q) = -u(q,p)`; hence `u(x,x) = 0`. | PROVED |
| `payoff_against_interior_nash` | Every strategy earns `0` against an interior symmetric Nash equilibrium of a zero-sum game. | PROVED |
| `klDiv_conserved` | Zero-sum symmetric game, interior symmetric Nash `x*`: `D(x* ‖ x(t))` is constant along every interior replicator trajectory. | BRIDGE |
| `klDiv_stays_positive` | Zero-sum symmetric game, interior symmetric Nash `x*`, interior replicator trajectory with `x(0) ≠ x*`: `D(x* ‖ x(t)) > 0` at every `t` (constant by `klDiv_conserved`). | PROVED |
| `no_convergence` | Zero-sum symmetric game, interior symmetric Nash `x*`, interior replicator trajectory with `x(0) ≠ x*`: the trajectory does not converge to `x*` (coordinatewise, `t → ∞`). | BRIDGE |
| `zeroSumRPS_isZeroSum`, `rpsCenter_isSymmetricNash` | Zero-sum RPS is zero-sum; the uniform mixture is its symmetric Nash equilibrium. | PROVED |
| `rps_no_convergence` | In zero-sum RPS every interior trajectory not starting at the centre has `D(center ‖ x(t)) > 0` at every `t` and does not converge to the centre (constancy of `D` is `klDiv_conserved`). | PROVED |
| (reading) | When every gain is another individual's loss, play orbits the equilibrium rather than settling on it. | THESIS |

## 9. Predictable means exploitable (`Signalling.Games.Exploitable`)

Source: J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295–320
(minimax, upstream `ZeroSumGame.minimax`). The exploitation lemma is a standard consequence; no
source is claimed for its exact form.

| Declaration | Statement in words | Label |
|---|---|---|
| `exploitable` | Finite zero-sum game with equilibrium `(p*, q*)` and value `v`; if every equilibrium has player-1 strategy `p*`, then every `p ≠ p*` has a pure column `j` that is a best reply to `p` (among all mixed replies) and gives `pᵀMeⱼ < v`. | PROVED |
| `pure_exploitable` | If moreover `p*` is completely mixed and player 1 has at least two actions, the same holds for every pure strategy. | PROVED |
| `u₁_eq`, `u₂_eq` | Player 1's payoff is `M`, player 2's is `−M`, in mixed strategies (unpacking the definition). | ILLUSTRATION |
| `ge_of_forall_pure` | A row strategy that earns at least `w` against every pure column earns at least `w` against every mixed column. | PROVED |
| `rpsZS` | Zero-sum RPS as a two-player zero-sum game. | DEFINITION |
| `rps_col` | Its column payoffs: `p₁ − p₂`, `p₂ − p₀`, `p₀ − p₁`. | PROVED |
| `rps_value` | The uniform strategy guarantees `0` and the uniform column holds every row to `0`. | PROVED |
| `rps_exploitable` | In zero-sum RPS every row strategy other than uniform, in particular every pure one, has a pure reply pushing it strictly below `0`. | PROVED |
| `rps_nash_center` | (uniform, uniform) is a Nash equilibrium of zero-sum RPS. | PROVED |
| `rps_nash_unique` | Every Nash equilibrium of zero-sum RPS has player-1 strategy uniform, so the uniqueness hypothesis of `exploitable` is met. | PROVED |
| `rps_pure_exploitable` | `pure_exploitable` applied to RPS: every pure strategy has a pure best reply holding it strictly below the value. | PROVED |
| (reading) | A high-dimensional individual whose next action the opponent cannot read off its record is, for that opponent, effectively mixed without randomising; any predictable rule other than the equilibrium mixture is exploitable. The theorem carries the second clause only. | THESIS |

## 10. Costly signalling: Spence's interval and a Grafen-style condition (`Signalling.Games.CostlySignals`)

Sources: M. Spence, *Job market signaling*, Q. J. Econ. 87 (1973), 355–374; J. G. Riley,
*Informational equilibrium*, Econometrica 47 (1979), 331–359 [verify]; A. Grafen, *Biological
signals as handicaps*, J. Theor. Biol. 144 (1990), 517–546. Upstream
`Unification.Signalling.Classical.SpenceGrafen` is a two-message version; this module uses a
continuum of signal levels.

Spence model: types `y_L < y_H`, education `e ≥ 0` at linear cost `c_t e` (`c_t > 0`), wages
`w(e) ∈ [y_L, y_H]`, on-path wages equal to productivity, no profitable deviation to any `e ≥ 0`.

| Declaration | Statement in words | Label |
|---|---|---|
| `IsSeparatingEq` | Separating equilibrium of the two-type Spence model, as above. | DEFINITION |
| `separating_low_zero` | In every separating equilibrium the low type chooses `e_L = 0`. | BRIDGE |
| `spence_separating_iff` | A separating equilibrium with high education `e_H` exists iff `(y_H − y_L)/c_L ≤ e_H ≤ (y_H − y_L)/c_H`. | BRIDGE |
| `spence_exists_iff` | Some separating equilibrium exists iff `c_H ≤ c_L`. | BRIDGE |
| `riley_least_cost` | When `c_H ≤ c_L`, `e_H = (y_H − y_L)/c_L` is a separating equilibrium, every separating equilibrium has at least this much education, and it gives the high type its highest separating payoff. The refinement that selects it (Cho–Kreps Intuitive Criterion) is not formalised. | BRIDGE |
| `IsHonestEq` | Qualities `0 … k`, signal cost `c_q · s`; four conditions: signals `s_q ≥ 0`, receiver response in `[w_0, w_k]`, response equal to `w_q` at `s_q`, no profitable deviation to any `s ≥ 0`. | DEFINITION |
| `antitone_of_honest` | With `w` strictly increasing and `c > 0`: if an honest equilibrium exists, marginal cost is weakly decreasing in quality. | PROVED |
| `idx`, `S` | Clamped index into the qualities; cumulative least-cost signal `S m = Σ_{l<m} (w_{l+1} − w_l)/c_l`. | DEFINITION |
| `idx_mono`, `idx_val` | Clamping is monotone and is the identity below `k` (unpacking `min`). | ILLUSTRATION |
| `S_bounds` | With `w` monotone, `c > 0` and `c` antitone, for `i ≤ j` at clamped indices `idx k ·`: `w_j − w_i ≤ c_i (S_j − S_i)` and `c_j (S_j − S_i) ≤ w_j − w_i`. | PROVED |
| `honest_exists_iff` | With `w` strictly increasing and `c > 0`, an honest equilibrium exists iff `c` is weakly decreasing in quality. | PROVED |

What `honest_exists_iff` is not: Grafen's theorem with general cost and benefit functions and
marginal rates of substitution. It is the linear-cost, benefit-of-revealed-quality case, with
the weak inequality (equal marginal costs still admit honest signalling, with equal incentive
constraints binding in both directions).
