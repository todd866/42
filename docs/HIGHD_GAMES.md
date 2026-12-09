# High-dimensional games: what is proved in Lean

Modules under `lean/Signalling/Games/`, imported by `Signalling.Games` and listed in
`exportedModules` in `lean/FortyTwoAudit.lean`. Each module ends in `#print axioms` lines; its
main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

Labels: BRIDGE (a classical result, re-proved in Lean in the exact model stated) / PROVED (a
new statement) / PROVED-WEAKER / CONDITIONAL / DEFINITION / ILLUSTRATION / NAMED PREMISE /
THESIS.

The author's reading behind this file: individuals with many possible actions, who see only
low-dimensional records of one another. Where a theorem carries part of that reading the table
says which part; the rest is THESIS.

## 1. Random games: one pure equilibrium on average, and scarce (`Signalling.Games.RandomGames`)

Sources: M. Dresher, J. Comb. Theory 8 (1970), 134–145 [verify]; I. Y. Powers, Int. J. Game
Theory 19 (1990), 277–286 [verify]; K. Goldberg, A. J. Goldman & M. Newman, J. Res. Nat. Bur.
Standards 72B (1968), 93–101 [verify].

Model: a draw assigns every player a best reply to every profile of the others, all draws
equally likely. This is what i.i.d. continuous payoffs induce (unique, uniform, independent
best replies). Section 4 proves the uniformity for each best reply; section 8 proves, for two
players, that the whole draw is uniform (independent across profiles and players) and that the
expected count is `1` from the payoffs directly; section 11 does the same for any finite number
of players, so the model is derived, not assumed.
Section 5 proves the `1/e` limit for the probability of
no pure equilibrium.

| Declaration | Statement in words | Label |
|---|---|---|
| `fib` | Number of functions `X → Y` sending `x` to `y`. | DEFINITION |
| `fib_eq`, `card_mul_fib` | All values are hit equally often: `|Y| · fib x y = |(X → Y)|` (which is `|Y|^|X|` by Mathlib's `Fintype.card_fun`). | PROVED |
| `Draw`, `IsNE2`, `numNE2` | Two-player draws, pure equilibria, their number. | DEFINITION |
| `card_draws_NE2` | Draws in which a fixed profile is an equilibrium factor into the two players' fibres. | PROVED |
| `two_player_profile_prob` | In an `m × n` game each profile is an equilibrium in exactly a `1/(mn)` fraction of draws. | BRIDGE |
| `two_player_expected_one`, `two_player_expected_one_real` | The expected number of pure equilibria is exactly `1`, for all positive `m, n` (both action sets nonempty). | BRIDGE |
| `two_player_expected_fraction` | The expected fraction of profiles that are pure equilibria is exactly `1/(mn)`. | BRIDGE |
| `square_profile_prob` | In an `N × N` game each profile is an equilibrium with probability `1/N²`. | BRIDGE |
| `Others`, `BR`, `restrict`, `IsNE`, `numNE` | Any finite number of players: draws, pure equilibria, their number. | DEFINITION |
| `card_draws_NE` | The draws making a fixed profile an equilibrium factor over players. | PROVED |
| `profile_prob` | Each profile is an equilibrium in exactly a `1/∏ₖ|Aₖ|` fraction of draws. | BRIDGE |
| `expected_one`, `expected_one_real` | With any finite number of players and finite nonempty action sets, the expected number of pure equilibria is exactly `1`. | BRIDGE |
| (reading) | As individuals' action spaces grow, the share of profiles from which no one wants to move falls like `1/N²` while the expected count stays at one: stable joint selection is scarce, so play among high-dimensional individuals is not expected to settle. The theorems carry the two numbers, not the reading. | THESIS |

## 2. The value of commitment (`Signalling.Games.Commitment`)

Sources: T. C. Schelling, *The Strategy of Conflict* (1960); B. von Stengel & S. Zamir,
*Leadership games with convex strategy sets*, Games Econ. Behav. 69 (2010), 446–457.

Model: the leader commits to a mixed strategy; the follower sees it and plays a pure best reply,
ties broken in the leader's favour.

| Declaration | Statement in words | Label |
|---|---|---|
| `IsFollowerBR`, `followerBR`, `commitValue`, `stackelbergValue` | Follower's pure best replies; the leader's payoff from committing to `p`; its supremum. | DEFINITION |
| `followerBR_nonempty`, `commitValue_le` | A best reply exists; commitment values are bounded. | PROVED |
| `support_isFollowerBR` | In a Nash equilibrium every column played with positive probability is a pure best reply. | BRIDGE |
| `nash_le_commitValue` | Committing to her equilibrium strategy gives the leader at least her Nash payoff. | BRIDGE |
| `nash_le_stackelberg` | The Stackelberg value is at least the leader's payoff in every Nash equilibrium. | BRIDGE |
| `exGame` | A 2 × 2 game in which the leader's `up` strictly dominates `down` and the follower wants to match. | DEFINITION |
| `ex_u₁`, `ex_u₂` | Its payoff formulas in mixed strategies. | PROVED |
| `pure_prob` | The point mass, unpacked. | ILLUSTRATION |
| `example_nash` | `(up, left)` is a Nash equilibrium. | PROVED |
| `example_strict` | Every Nash equilibrium pays the leader `1`; committing to `down` pays at least `2`. | PROVED |
| `example_stackelberg_strict` | So every Nash payoff of the leader is strictly below the Stackelberg value. | PROVED |

## 3. Commitment as a priced record (`Signalling.Games.PricedRecord`)

Timeline: player 1 may buy, at cost `κ`, a public device that forfeits a bond `β` unless she
later plays `a_c`; player 2 sees the record and moves; player 1 then moves. `chosen_isReply`
shows that, in the tempted payoff `temptU T` (breaking is worth `T` more than keeping), the
constant rule playing the upstream keep/break choice `SelfOpaque.chosen T c 1` is a stage-3 best
reply with target `keep` and bond `c`. Premises (generic payoffs, stated as hypotheses): unique
best replies `r₀` without the device, unique choices `b₀` and `b_c` for player 2, and a bond
large enough to make `a_c` the strict best reply.

| Declaration | Statement in words | Label |
|---|---|---|
| `later`, `IsReply1`, `IsChoice2` | Player 1's stage-3 payoff with or without the device; subgame-perfect replies and choices. | DEFINITION |
| `reply_without`, `reply_with` | Player 1's later reply is `r₀` without the device and the constant `a_c` with it. | PROVED |
| `choice_without`, `choice_with` | Player 2 then chooses `b₀`, respectively `b_c`. | PROVED |
| `spe_without`, `spe_with` | Under the premises, `(r₀, b₀)` and `(a_c always, b_c)` are subgame-perfect plays, so `buy_iff` is not vacuous. | PROVED |
| `temptU` | The tempted circumstance of `SelfOpaque`: breaking is worth `T` more than keeping. | DEFINITION |
| `chosen_isReply` | In the tempted payoff `temptU T`, the constant rule playing `SelfOpaque.chosen T c 1` is a stage-3 best reply with target `keep` and bond `c`. | PROVED |
| `buy_iff` | In every subgame-perfect play, buying is strictly better iff `κ < u₁ a_c b_c − u₁ (r₀ b₀) b₀`, and indifferent iff equal. The gain counts player 1's own change of action as well as player 2's changed response. The bond is never paid on the path. | PROVED |
| `exU₁`, `exU₂` | The payoffs of `Commitment.exGame` (defined as them), with player 1 moving last. | DEFINITION |
| `example_threshold` | The premises hold for target `down` with bond `2`, the device changes the reply, and the threshold is `1`. | PROVED |
| `example_buy_iff` | The two plays are subgame perfect and buying is strictly better iff `κ < 1`. | PROVED |
| (reading) | A commitment is a recorded, priced change to one's own future payoffs; `κ` is the price of writing the record. Any Landauer-style reading of that price is not carried by a theorem. | THESIS |

## 4. Uniform best replies from i.i.d. continuous payoffs (`Signalling.Games.ArgmaxUniform`)

Closes the first gap in section 1, for a single player and a single profile of the others.
Independence across profiles and players is in section 8 (two players) and section 11 (any
finite number).

| Declaration | Statement in words | Label |
|---|---|---|
| `Wins`, `Ties`, `Exchangeable` | Entry `i` strictly largest; two entries equal; law invariant under coordinate permutations. | DEFINITION |
| `measurable_perm`, `measurableSet_wins`, `wins_preimage`, `wins_disjoint`, `compl_ties_subset` | Measurability; swapping `i` and `j` maps one winning event to the other; winning events are disjoint and cover the tie-free set. | PROVED |
| `argmax_uniform` | Exchangeable law, ties of probability `0`: each index is the strict argmax with probability exactly `1/n`. | BRIDGE |
| `pi_exchangeable` | I.i.d. coordinates are exchangeable. | BRIDGE |
| `pi_no_ties` | If every point has probability `0` under the common law, ties have probability `0`. | BRIDGE |
| `iid_argmax_uniform` | So with i.i.d. continuous payoffs each action is the unique best reply with probability `1/n`. | BRIDGE |

## 5. No pure equilibrium: the `1/e` limit (`Signalling.Games.NoEquilibrium`)

Closes the second gap in section 1. Same model as section 1, two players, `N × N`.

| Declaration | Statement in words | Label |
|---|---|---|
| `load`, `pNo`, `P` | `load c j = |{i | c i = j}|`, the rows the column player answers with `j`; fraction of draws with no pure equilibrium; its conditional value given the column player's replies. | DEFINITION |
| `sum_load`, `load_le`, `card_ne`, `card_noNE`, `one_sub_nonneg`, `prod_exp`, `exp_mul_le`, `one_sub_sum_le_prod`, `update_card`, `pair_card`, `sum_sq_eq` | Counting and inequality lemmas. | PROVED |
| `noNE_iff` | A draw has no pure equilibrium iff `c (r j) ≠ j` for every column `j`. | PROVED |
| `pNo_eq` | Exact formula: `pNo N = N^{-N} Σ_c ∏_j (1 − load c j / N)`. | PROVED |
| `P_le` | For every reply map `c` of the column player, `P c ≤ 1/e`. | PROVED |
| `pNo_le` | `pNo N ≤ 1/e` for every `N ≥ 1`. | PROVED |
| `sum_sq_load` | `Σ_c Σ_j (load c j)² = N^N (2N − 1)`. | PROVED |
| `P_ge` | For every reply map `c`, `P c ≥ (1/e)(1 − Σ_j (load c j / N)²)`. | PROVED |
| `pNo_ge` | `pNo N ≥ (1/e)(1 − (2N − 1)/N²)` for every `N ≥ 1`. | PROVED |
| `pNo_tendsto` | The probability of no pure equilibrium tends to `1/e`. | BRIDGE |

## 6. Coordination failure grows with the number of actions (`Signalling.Games.Coordination`)

Model: two individuals; matching on action `i` pays both `d i > 0`, mismatching pays `0`. If the
`d i` are distinct one equilibrium is payoff-dominant, and individuals who share that selection
rule coordinate; the `1/N` below is for individuals with no common selection rule.

| Declaration | Statement in words | Label |
|---|---|---|
| `u`, `IsPureNE` | Common payoff; pure Nash equilibrium. | DEFINITION |
| `diag_strict` | Every matched profile is a strict Nash equilibrium. | PROVED |
| `pureNE_iff` | The pure Nash equilibria are exactly the matched profiles. | PROVED |
| `coordination_prob` | Two individuals picking equilibrium actions uniformly and independently reach an equilibrium with probability exactly `1/N`. | PROVED |
| `miscoordination_prob` | They miss with probability `1 − 1/N`. | PROVED |
| (reading) | The selection problem grows with dimension: with many actions and no shared low-dimensional record to select by, coordination fails almost surely. | THESIS |

## 7. Commitment through an imperfect record (`Signalling.Games.OpaqueCommitment`)

Sources: K. Bagwell, *Commitment and observability in games*, Games Econ. Behav. 8 (1995),
271–280; E. van Damme & S. Hurkens, Games Econ. Behav. 21 (1997), 282–308. The follower sees a
signal of the leader's action through an upstream `SelfOpaque.SelfChannel`. Pure strategies
only; mixed equilibria of the imperfectly observed game, which can approximate the commitment payoff, are not
formalised.

| Declaration | Statement in words | Label |
|---|---|---|
| `U`, `IsPureEq`, `FullSupport` | Expected payoff over the signal; pure equilibrium of the imperfectly observed game; every signal possible under every action. | DEFINITION |
| `U_const` | Against a follower who ignores the signal, payoffs are the simultaneous-game payoffs. | PROVED |
| `follower_best_reply` | After every signal that can occur, the follower best-replies to the equilibrium action. | BRIDGE |
| `sum_on_support` | A rule constant on the support of a signal law gives the constant payoff. | PROVED |
| `opaque_collapse` | Unobserved commitment: with an opaque channel (`SelfOpaque.IsOpaque`) and a unique best reply `b`, `(a, b)` is a pure Nash equilibrium of the simultaneous game and the leader earns `u₁ a b`. | BRIDGE |
| `fullSupport_collapse` | Imperfectly observed commitment (Bagwell): with a full-support channel, however informative, and a unique best reply `b`, the follower always plays `b`, `(a, b)` is a pure Nash equilibrium of the simultaneous game, and the leader earns `u₁ a b`. | BRIDGE |
| `simultaneous_to_imperfect` | Every pure Nash equilibrium of the simultaneous game is a pure equilibrium of the imperfectly observed game, for every channel. | BRIDGE |
| `example_observed` | In `exGame` with the identity channel, the leader has a pure equilibrium paying `2`. | PROVED |
| `example_opaque`, `example_fullSupport` | With any opaque channel, and with any full-support channel, every pure equilibrium has the leader playing up and earning `1`. | PROVED |
| `example_opaque_exists`, `example_fullSupport_exists` | Channels of each kind with such an equilibrium exist. | PROVED |
| (reading) | A commitment works only through a record the other can read; through an opaque record its value is lost. | THESIS |

## 8. Independent best replies and one equilibrium, from the payoffs (`Signalling.Games.IndependentReplies`)

Closes, for two players, the independence gap left open after section 4. An `m × n` game has all `2 m n` payoff
entries i.i.d. from a law with no point masses. The row player's payoffs are stored column by
column and the column player's row by row; this only relabels the entries.

| Declaration | Statement in words | Label |
|---|---|---|
| `Payoffs`, `law` | Payoff entries of an `m × n` game; the i.i.d. product law. | DEFINITION |
| `law_fst`, `law_snd`, `measurableSet_ties`, `measurableSet_NESet` | Marginals of one column (row) of payoffs; measurability. | PROVED |
| `RowBR`, `ColBR` | The strict best replies equal a given function at every profile of the opponent. | DEFINITION |
| `rowBR_marginal`, `colBR_marginal` | Each strict best reply at each profile is uniform. | BRIDGE |
| `draw_prob` | The draw of best-reply functions is uniform: each of the `mⁿ nᵐ` draws has probability `m⁻ⁿ n⁻ᵐ`. | BRIDGE |
| `draw_indep` | That probability is the product of the marginals: best replies at different profiles and of different players are independent. | BRIDGE |
| `IsPureNE`, `NESet`, `numPureNE` | Pure Nash equilibrium with weak inequalities; its event; the number of them. | DEFINITION |
| `ne_prob` | Each profile is a pure Nash equilibrium with probability exactly `1/(m n)` (weak and strict equilibria differ only on ties, which have probability `0`). | BRIDGE |
| `expected_numPureNE` | The expected number of pure Nash equilibria is exactly `1`. | BRIDGE |

## 9. Payoff dominance against risk dominance (`Signalling.Games.Selection`)

Source: J. C. Harsanyi & R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT
Press (1988). Symmetric `2 × 2` game: `a = u(A,A)`, `b = u(A,B)`, `c = u(B,A)`, `d = u(B,B)`;
a coordination game when `c < a` and `b < d`; `(A, A)` risk-dominates when
`(a − c)² > (d − b)²`.

In the `N`-action pure coordination game of section 6 (zero off the diagonal) the two criteria
always agree, so that model cannot show a selection conflict. The conflict appears in the
symmetric `2 × 2` game. The exact `2/3` below holds for every law with no point masses that is
symmetric about some centre (uniform on an interval, normal). Other laws are not formalised
here.

| Declaration | Statement in words | Label |
|---|---|---|
| `RiskDom2` | Risk dominance in the `2 × 2` restriction to two actions (product of deviation losses). | DEFINITION |
| `riskDom_iff_payoff` | In pure coordination, `(i, i)` risk-dominates `(j, j)` iff `d j < d i`: the criteria always agree. | PROVED |
| `CoordGame`, `RiskA`, `RiskB`, `Agree` | Coordination game; risk dominance of each equilibrium; the payoff-dominant equilibrium is also risk dominant. | DEFINITION |
| `example_conflict` | A stag hunt `(10, 0, 9, 5)`: `(A, A)` pays more, `(B, B)` risk-dominates. | ILLUSTRATION |
| `L`, `R`, `H`, `H'`, `O1`, `O2`, `O3`, `flipP`, `mirrorP` | Linearised risk regions, the two payoff-dominance halves, three orderings, two coordinate permutations. | DEFINITION |
| `coord_agree_eq`, `le_of_sub_null`, `perm_pre`, `ms_lt'`, `ms_L`, `ms_R`, `ms2`, `ms3`, `ties_null`, `mem_ties`, `bd_null`, `L_R_cover`, `L_R_disjoint`, `reflect_pre`, `half` | Set identities, null boundaries, symmetry lemmas (`reflect_pre`: the reflection composed with `flipP` preserves the law). | PROVED |
| `flipP_0`–`flipP_3`, `mirrorP_0`–`mirrorP_3` | Values of the two hand-set coordinate permutations (`decide`). | DEFINITION |
| `coord_prob` | With i.i.d. payoffs from a law with no point masses, a coordination game arises with probability `1/4`. | PROVED |
| `agree_ratio` | For such a law symmetric about some centre: `3 · P(coordination ∧ agree) = 2 · P(coordination)`. | PROVED |
| `agree_prob` | For i.i.d. payoffs from an atomless law symmetric about a centre, `P(coordination ∧ agree) = 1/6`. | PROVED |
| `agree_cond` | For i.i.d. payoffs from an atomless law symmetric about a centre, given a coordination game, the payoff-dominant equilibrium is risk dominant with probability exactly `2/3`. | PROVED |
| (reading) | Payoffs alone do not settle selection: for symmetric payoff laws, in a third of random coordination games the two standard criteria point to different equilibria, so selection needs a shared code beyond the payoffs. | THESIS |

## 10. Focal points as shared codes (`Signalling.Games.FocalPoints`)

Sources: T. C. Schelling, *The Strategy of Conflict* (1960); R. Sugden, *A theory of focal
points*, Economic Journal 105 (1995), 533–550 [verify]; V. P. Crawford & H. Haller,
Econometrica 58 (1990), 571–595 [verify].

A code is a shared labelling of the `N` actions of the pure coordination game (section 6). A
strategy without access to anything else must be unchanged by every relabelling of actions
that preserves the code (Crawford and Haller's symmetry condition). The condition matters:
"symmetric" in the weaker sense of both individuals using the same mixed strategy does not bound
coordination by `1/N`: a shared pure strategy gives `1` (`same_strategy_counterexample`).

| Declaration | Statement in words | Label |
|---|---|---|
| `IsDist`, `Invariant`, `coord`, `cls`, `Focal`, `delta`, `rule` | Mixed strategy; invariance under code-preserving relabellings; probability of a match; class size; the only action with its label; point mass; "pick the uniquely labelled action". | DEFINITION |
| `const_on_class`, `mul_cls_le` | Invariant strategies are constant on classes and put at most `1/|class|` on each action. | PROVED |
| `delta_dist`, `coord_delta` | A point mass is a mixed strategy; it matches itself with probability `1`. | PROVED |
| `coord_le` | If every class has at least `m` actions, an invariant strategy coordinates with any strategy with probability at most `1/m`. | PROVED |
| `no_code_uniform`, `no_code_coord` | With no code the only invariant strategy is uniform, and coordination has probability exactly `1/N`. | BRIDGE |
| `no_code_eq_coordination` | That equals the fraction of matched profiles in `Coordination.coordination_prob`. | PROVED |
| `focal_invariant` | The point mass on a focal action is invariant. | PROVED |
| `rule_coordinates` | With exactly one focal action, the rule is invariant, two followers match with probability `1`, and the match is a strict equilibrium. | PROVED |
| `example_code` | Three actions labelled `0, 1, 1`: exactly one focal action. | ILLUSTRATION |
| `code_value` | If the code has exactly one focal action, some invariant strategy self-coordinates with probability `1`; with the constant labelling, every invariant strategy coordinates with any strategy at `1/N`. | PROVED |
| `same_strategy_counterexample` | Without invariance, both picking action `0` coordinates with probability `1 > 1/N`. | ILLUSTRATION |
| (reading) | Codes are what make selection possible in high-dimensional games; the payoffs alone leave the actions interchangeable. | THESIS |

## 11. Any number of players, from i.i.d. payoffs (`Signalling.Games.ManyPlayerReplies`)

Finitely many players, player `k` with `n k ≥ 1` actions; for every player and every profile of
the others, the payoffs to that player's actions are entries i.i.d. from a law with no point
masses.

| Declaration | Statement in words | Label |
|---|---|---|
| `Act`, `Payoffs`, `law`, `DrawSet`, `IsPureNE`, `NESet`, `numPureNE` | Actions; payoff vectors; the i.i.d. product law; the event that the strict best replies equal a draw; pure Nash equilibrium (weak inequalities); its event; the number of them. | DEFINITION |
| `law_eval`, `measurableSet_NESet` | Marginal of one payoff vector; measurability. | PROVED |
| `draw_prob_prod` | Each best-reply draw `F` has probability `∏ₖ ∏ₒ 1/n k`. | BRIDGE |
| `draw_prob` | `|BR|` times that probability is `1`: the draw is uniform, the model of section 1. | BRIDGE |
| `draw_indep` | That probability is the product of the single best-reply probabilities over players and profiles. | BRIDGE |
| `ne_prob` | Each profile is a pure Nash equilibrium with probability exactly `∏ₖ 1/n k`. | BRIDGE |
| `expected_numPureNE` | The expected number of pure Nash equilibria is exactly `1`. | BRIDGE |
| `isPureNE_iff_isNE`, `numPureNE_eq` | When the strict best replies are a draw `F`, the payoff game's pure equilibria are exactly `F`'s (`RandomGames.IsNE`), and the counts agree. | PROVED |
| `measurableSet_drawSet`, `drawSet_disjoint`, `ae_mem_drawSet` | Draw events are measurable, disjoint, and cover almost every payoff. | PROVED |
| `expected_eq_model` | The expected count equals the model average `(Σ_F numNE F)/|BR|`. | PROVED |
| `expected_one_via_model` | With the sum identity `RandomGames.expected_one` (`Σ_F numNE F = |BR|`), the expected count is `1`, now derived from the payoffs. | BRIDGE |

## 12. The reach of a code (`Signalling.Games.CodeReach`)

A code partitions the `N` actions into labelled classes of sizes `s₁, …, s_k`; strategies are
invariant under code-preserving relabellings (section 10). The best two such individuals can
do is to pick uniformly within a smallest class (the rarity rule of variable-frame theory:
M. Bacharach (1993); M. C. W. Janssen, Theory and Decision 50 (2001), 119–148 [verify]). The
model assumes the labels are shared, not only the partition. Remark, not proved here: with only
the partition shared, classes of equal size would be interchangeable too (two singleton classes
would give `1/2`, not `1`).

| Declaration | Statement in words | Label |
|---|---|---|
| `uniformOn`, `Reachable` | Uniform over one class; coordination probabilities reachable by two invariant strategies. | DEFINITION |
| `cls_pos`, `uniformOn_invariant`, `uniformOn_dist`, `coord_uniformOn`, `exists_min_class` | Classes are nonempty; uniform over a class is an invariant strategy matching with itself with probability `1/s`; a smallest class exists. | PROVED |
| `max_coord` | The largest reachable coordination probability is exactly `1/min sᵢ`. | BRIDGE |
| `max_coord_no_code` | With no code it is `1/N`, the fraction counted in `Coordination.coordination_prob`. | PROVED |
| `focal_iff_cls`, `max_coord_singleton` | An action is focal (section 10) iff its class is a singleton; then the value is `1`. | PROVED |
| `refine_cls_le`, `refine_value` | Refining a code never enlarges a class, so never lowers the value. | PROVED |
| (reading) | A code's value is how finely it resolves the actions; its reach is its finest class. | THESIS |

## 13. Selection with many actions (`Signalling.Games.MultiSelection`)

Symmetric `N`-action game, payoff `U i j` for playing `i` against `j`; a coordination game when
every matched profile is a strict equilibrium. `(i, i)` risk-dominates `(j, j)` when it does in
the `2 × 2` game on `{i, j}`; the multi-action selection is an action that risk-dominates every
other.

The probability that payoff dominance and pairwise risk
dominance coincide, with all payoffs i.i.d., has no law-free value: at `N = 3` simulation gives
`0.39` (uniform) and `0.48` (normal), both symmetric laws. Simulation (seed 2; 20 000 games per
point for uniform and normal, 5 000 for exponential and Pareto; conditioned on a coordination
game) gives for `N = 2, 3, 5, 10, 20`: uniform `0.67, 0.39, 0.11, 0.003, 0.000`, normal
`0.67, 0.48, 0.28, 0.10, 0.02`; for `N = 3, 5, 10, 20, 40`: exponential
`0.73, 0.62, 0.50, 0.41, 0.35`, Pareto with index `1/2` `0.95, 0.97, 0.98, 0.996, 0.999`. So it
falls in simulation for light tails and rises towards `1` for heavy tails (not formalised). The
exact theorem below covers the special case in which matched payoffs are equal, so payoffs
select nothing, and off-diagonal payoffs are i.i.d. below them from a law with no point masses;
there risk dominance is a uniformly random tournament.

Why the general case is not pinned down exactly here (neither option of the brief was achieved).
For `N = 3` and uniform payoffs the agreement probability should be a rational number (not
formalised): the agreement event, given a coordination game, is
cut out of the unit cube in `ℝ⁹` by linear inequalities among sums of payoffs, so the
probability is a polytope volume (a sum over which action is payoff dominant and over the
orderings that fix it). It is not ordinal: risk dominance compares sums, so it cannot be
reduced to counting orderings as in sections 4 and 9. Computing it needs an exact polytope
volume in nine dimensions, and proving it in Lean needs iterated integrals over that
polytope; neither is attempted. `winner_prob_strictAnti` is monotone in `N`, but it holds for
every law, so it does not settle a tail direction.

| Declaration | Statement in words | Label |
|---|---|---|
| `IsCoord`, `RD`, `PayoffDom`, `RDWinner` | Coordination game; pairwise risk dominance (deviation-loss products); strict payoff dominance; risk-dominating every other action. | DEFINITION |
| `rd_iff_sum`, `rd_asymm` | On a coordination game, risk dominance compares `U i i + U i j` with `U j j + U j i`; it is asymmetric. | PROVED |
| `rd_two` | For two actions it is `Selection.RiskA`. | PROVED |
| `cycleGame` | A `3`-action coordination game with matched payoffs `10, 10.1, 10.2`. | DEFINITION |
| `cycle_example` | In it action `2` is strictly payoff dominant, risk dominance cycles `0 ≻ 1 ≻ 2 ≻ 0`, and no action risk-dominates both others. | ILLUSTRATION |
| `Pair`, `Omega`, `game`, `Below`, `Box`, `law`, `LawBelow`, `WinnerExists` | Equal matched payoffs `c`, off-diagonal payoffs i.i.d. per unordered pair; the event that a pairwise risk-dominant action exists. | DEFINITION |
| `game_diag`, `game_lt`, `game_lt_c`, `game_coord`, `rd_game`, `winner_iff_box`, `box_disjoint`, `measurableSet_box`, `card_pairs_with`, `below_ae` | Below `c` the game is a coordination game, risk dominance is `U j i < U i j`, and a winner is a box event; counting and null-set lemmas. | PROVED |
| `half_lt` | Of two i.i.d. draws with no point masses, each is larger with probability `1/2`. | BRIDGE |
| `box_prob` | For a law with no point masses, the box of a given action (it wins every pairwise off-diagonal comparison) has probability `(1/2)^(N−1)`. Under `LawBelow` the box is, up to a null set, the event that the action risk-dominates all others (`winner_iff_box`, `below_ae`). | PROVED (cf. Moon 1968) |
| `winner_prob` | With equal matched payoffs `c` and off-diagonal payoffs i.i.d. below `c` from a law with no point masses, a pairwise risk-dominant action exists with probability exactly `N / 2^(N−1)`. | PROVED (cf. Moon 1968) |
| `winner_prob_tendsto` | `N / 2^(N−1) → 0`. | PROVED |
| `winner_prob_strictAnti` | `N / 2^(N−1)` strictly decreases from `N = 2` on. | PROVED |
| (reading) | The selection problem grows with dimension. Carried here only when payoffs select nothing (equal matched payoffs) and, in simulation, for light-tailed payoff laws; it fails in simulation for heavy-tailed laws. | THESIS |

## 14. Stochastic stability selects risk dominance (`Signalling.Games.StochasticStability`)

Related sources: M. Kandori, G. J. Mailath & R. Rob, Econometrica 61 (1993), 29–56; H. P. Young,
Econometrica 61 (1993), 57–84. Model: `N` individuals play the symmetric `2 × 2` coordination
game against the population; each period each mutates (switches action) independently with
probability `ε`, then all revise simultaneously to the strict best reply. Observed at
conventions, the process is a two-state chain; its transition probabilities are binomial tail
sums. A mutant count at which the two actions tie is in neither sum, so it does not tip;
`NoTie` is not a hypothesis of the limit theorems. The limit is proved directly for this chain,
so no Freidlin–Wentzell premise is needed. This mutate-then-best-reply chain and its gap
condition are not claimed to be the theorems of those papers. The selection theorem below
needs the gap condition, not only strict risk dominance: with `N = 3`, `a − c = 3`, `d − b = 2`, `A` is risk dominant but both resistances
are `2`, `qBA = qAB`, and the weight of all-`A` is `1/2` for every `0 < ε < 1`.

| Declaration | Statement in words | Label |
|---|---|---|
| `ToA`, `ToB`, `NoTie`, `binTerm`, `qBA`, `qAB`, `piA`, `piB`, `resB`, `resA`, `Gap` | Tipping conditions; no tie state; mutation probabilities; transition probabilities between conventions; stationary weights; resistances (least number of mutations that tips each convention); basins differing by a whole individual. | DEFINITION |
| `stationary_unique` | If `qBA + qAB > 0`, `(πA, πB)` is the unique stationary distribution of the two-state chain. | PROVED |
| `noTie_dichotomy` | Without ties, at every state exactly one action is the strict best reply. | PROVED |
| `gap_iff_res` | The gap is exactly `resB < resA`. | PROVED |
| `gap_riskDominant` | The gap forces `A` to be risk dominant. | PROVED |
| `toA_N`, `toB_N`, `toA_mono`, `toB_mono`, `toB_imp_toA`, `binTerm_nonneg`, `qBA_ge`, `qAB_le`, `piB_nonneg` | Tipping is monotone in the number of mutants; if `A` is risk dominant, whatever tips all-`A` tips all-`B`; binomial bounds. | PROVED |
| `res_le` | If `A` is risk dominant, leaving all-`B` needs no more mutations than leaving all-`A`. | PROVED |
| `res_lt` | Strictly fewer, given the gap. | PROVED |
| `gap_of_large` | The gap holds once `N((a − c) − (d − b)) > (a − c) + (d − b)`. | PROVED |
| `piB_le` | If `b < d`, `c < a` and `Gap`, then for `0 < ε ≤ 1/2`, `πB ≤ 4^N ε`. | PROVED |
| `piB_tendsto`, `piA_tendsto` | If `b < d`, `c < a` and `Gap`, as `ε → 0` the stationary distribution of this chain concentrates on all-`A`. | PROVED (cf. Kandori–Mailath–Rob 1993; Young 1993) |
| `selects_riskDominant` | If `c < a`, `b < d` and `N((a − c) − (d − b)) > (a − c) + (d − b)` (which makes `A` risk dominant), the weight of all-`A` in this chain tends to `1`. | PROVED (cf. Kandori–Mailath–Rob 1993; Young 1993) |
| (reading) | Dynamics act as a selection code: where payoffs leave two conventions, the rare-mutation dynamics select the one that is harder to leave. | THESIS |

## 15. Conventions on a cycle (`Signalling.Games.LocalConventions`)

Source: G. Ellison, *Learning, local interaction, and coordination*, Econometrica 61 (1993),
1047–1071. The lemmas here are deterministic contagion without mutation and are not claimed to
be that paper's theorems. `N ≥ 3` individuals on a cycle, each playing the
`2 × 2` coordination game with its two neighbours; simultaneous best-reply revision. With two
neighbours, if `A` is risk dominant, one neighbour playing `A` already makes `A` the best reply
(`step_eq`; the converse is not proved). Under simultaneous revision `2` is the smallest
contiguous block that persists and grows; a single seed reverts itself, and on a cycle of `3`
the seed at `0` still takes over. The single-seed orbit on longer cycles is not formalised.

| Declaration | Statement in words | Label |
|---|---|---|
| `pay`, `step`, `Block` | Payoff against one neighbour; simultaneous best reply (ties keep `B`); a contiguous block playing `A`. | DEFINITION |
| `step_eq` | If `A` is risk dominant, an individual plays `A` next iff a neighbour plays `A`. | PROVED |
| `block_spread`, `block_iterate` | If `A` is risk dominant, a block of at least two `A`s grows by one at each end every period. | PROVED (cf. Ellison 1993) |
| `block_all` | A block of length at least `N` is the whole cycle. | PROVED |
| `spread_all` | If `A` is risk dominant, from a block of at least two `A`s everyone plays `A` after `N` periods. | PROVED (cf. Ellison 1993) |
| `allA_fixed` | All-`A` is absorbing. | PROVED |
| `single_seed_reverts` | A single `A` among `B`s plays `B` next period: `2` is the smallest persisting block. | PROVED |
| `three_cycle_takeover` | On a cycle of `3`, a single seed at `0` takes over within four periods. | ILLUSTRATION |
| (reading) | Local contact lets the risk-dominant convention spread from a seed of two, so the selection runs fast on a network. | THESIS |

## 16. The chain-store paradox (`Signalling.Games.ChainStore`)

Source: R. Selten, *The chain store paradox*, Theory and Decision 9 (1978), 127–159. One
incumbent, `N` entrants in sequence, complete information; strategies depend on the whole
history. `IsSPE` here means one-shot deviation; its equivalence with Nash equilibrium in every
subgame is not proved for this encoding. Section 20 proves the one-shot deviation principle in a
separate `2N`-move encoding of the same game and proves the result there on the standard
definition; the two encodings are not formally linked.

| Declaration | Statement in words | Label |
|---|---|---|
| `Outcome`, `Payoffs`, `Profile`, `incPay`, `entPay`, `resp`, `outcome`, `U`, `IsSPE`, `accommodate` | Round outcomes; stage payoffs; history-dependent strategies; continuation payoff; the one-shot form of subgame perfection; the accommodating profile. | DEFINITION |
| `chain_store` | If fighting pays less than accommodating in the round and accommodated entry pays the entrant, then in every profile satisfying `IsSPE` (no profitable one-shot deviation), at every history, the entrant enters and the incumbent accommodates, for any finite `N`. The standard-definition form is `chain_store_spe` (section 20). | PROVED (cf. Selten 1978) |
| `accommodate_spe` | That profile is subgame perfect. | PROVED |

## 17. Reputation in the finite chain store (`Signalling.Games.KrepsWilson`)

Sources: D. M. Kreps & R. Wilson, J. Econ. Theory 27 (1982), 253–279; P. Milgrom & J. Roberts,
J. Econ. Theory 27 (1982), 280–312. Prior `μ` that the incumbent is a tough type that always
fights; normal incumbent `a > 1` out, `0` accommodate, `−1` fight; entrant `0` out, `b` accommodated,
`b − 1` fought, `0 < b < 1`. The key lemmas; the equilibrium itself is constructed in section 21,
which shows that `kwFight` is the fight probability it implies.

| Declaration | Statement in words | Label |
|---|---|---|
| `fightProb`, `postFight`, `postAcc`, `entryPay`, `beta`, `kwFight`, `K` | Fight probability; Bayes posteriors; entrant's payoff; the normal type's mixing; equilibrium fight probability; number of final rounds in which entering is strictly profitable at belief `μ`. | DEFINITION |
| `entryPay_eq` | Entering pays `b − f`, `f` the fight probability. | PROVED |
| `posterior_acc` | The accommodation posterior `postAcc` is `0` (its numerator is `p · 0`). As Bayes' rule this needs `(1 − p)(1 − β) ≠ 0`; otherwise the value is Lean's `x / 0 = 0`. | DEFINITION |
| `postFight_ge`, `postFight_one` | After a fight the belief does not fall; if the normal type fights for certain it is unchanged. | PROVED |
| `fightProb_beta`, `posterior_hits` | For `p < 1`, `q > 0`: with `β(p, q)` as the normal type's fight weight, `fightProb` is `p/q`, and (for `p > 0`) the posterior after a fight is `q`. These are probabilities only when `0 ≤ p ≤ q ≤ 1`. | PROVED |
| `beta_lt_one_iff` | For `p < 1`, `q > 0`: `β(p, q) < 1` iff `p < q`. | PROVED |
| `deterred_iff` | Against the equilibrium fight probability (section 21), entering pays at most `0` (staying out is a best reply) iff the belief is at least `b^k`; at equality the entrant is indifferent. | PROVED (cf. Kreps–Wilson 1982) |
| `entry_rounds` | At belief `μ` with `k ≥ 1` rounds left, entering pays at most `0` iff `k > K(μ, b) = ⌈log μ / log b⌉ − 1`. No history appears; that the belief stays at `μ` until the first entry is part of the profile of section 21. | PROVED (cf. Kreps–Wilson 1982) |
| `fights_early` | With at least `K + 2` rounds left, `kwFight` at belief `μ` is `1`. | PROVED |
| `fight_keeps_deterrence` | Fighting with reputation `p ≥ b^(k−1)` keeps the belief at `p`, and entering then pays the next entrant at most `0`. | PROVED |
| `accommodate_invites` | After accommodating, the belief is `0` and entering pays every later entrant a positive amount. | PROVED |
| `mimic_pays` | Arithmetic: if `a > 1` and `c ≥ 0`, then `−1 + a + c > 0`. The incentive to fight is `KrepsWilsonEq.incumbent_support`. | ILLUSTRATION |

## 18. The Fudenberg–Levine reputation bound (`Signalling.Games.FudenbergLevine`)

Source: D. Fudenberg & D. K. Levine, Econometrica 57 (1989), 759–778. A long-run player against
short-run opponents, prior `μ₀ > 0` on a commitment type playing the Stackelberg action `a*`, along
any history on which `a*` is always played.

| Declaration | Statement in words | Label |
|---|---|---|
| `pred`, `post`, `badCount` | Predicted probability of `a*`; Bayes posterior along the history; number of periods with prediction at most `1 − ε`. | DEFINITION |
| `pred_ge`, `pred_le_one`, `post_mem`, `prior_le_prod` | Beliefs stay in `(0, 1]`; the prior is at most the product of the predictions. | PROVED |
| `count_bound` | The number of periods in which the prediction of `a*` is at most `1 − ε` is at most `log μ₀ / log (1 − ε)`, for every horizon. | BRIDGE |
| `StackelbergPremise` | In periods where the prediction exceeds `1 − ε`, the opponent's reply gives at least `v`. Discharged for finite stage games in section 22. | NAMED PREMISE |
| `payoff_bound` | Under the premise, the normalised discounted payoff over `T` periods is at least `(1 − δ^T) v − (1 − δ) L (v − m)`, `L = log μ₀ / log (1 − ε)`. | BRIDGE |
| `bound_tendsto_T`, `bound_tendsto_delta` | The bound tends to `v − (1 − δ) L (v − m)` as `T → ∞`, and that tends to `v` as `δ → 1`. | PROVED |
| (reading) | A reputation for toughness pays: a patient player needs only a small prior of being committed to get close to the Stackelberg payoff. | THESIS |

## 19. The cost of toughness (`Signalling.Games.ToughPartners`)

A partner chooses the best available option among a tough individual (leaving the partner `uT`),
a fair one (`uF > uT`) and its outside option `w`. A choice model without capacities or matching
frictions.

| Declaration | Statement in words | Label |
|---|---|---|
| `Choice`, `value`, `Avail`, `IsBest` | Options; what each leaves the partner; availability; best available choice. | DEFINITION |
| `avoid_tough_if_fair` | With a fair individual available, dealing with the tough one is never best. | PROVED |
| `tough_best_iff`, `good_options_avoid` | With only the tough one available, dealing with it is best iff `w ≤ uT`; partners with `w > uT` never deal with it. | PROVED |
| `tough_clientele_subset`, `lost_partner` | The tough one's partners would all deal with a fair one; for partners with `uT < w ≤ uF`, dealing with the fair one is best when the tough one is unavailable, and dealing with the tough one is not best when the fair one is unavailable (at `w = uF` the outside option ties with the fair one). | PROVED |
| `tough_mean_outside` | The mean outside option of the tough one's partners is at most `uT`. | PROVED |
| (reading) | A reputation for fighting is a locked-in strategy: opponents concede, and only partners without alternatives deal with you. | THESIS |

## 20. The one-shot deviation principle (`Signalling.Games.OneShot`)

Source: D. Fudenberg & J. Tirole, *Game Theory* (1991), the one-stage deviation principle. Finite-horizon games
of perfect information, pure strategies, a fixed action set. The chain store is encoded with `2N`
moves; after "stay out" the incumbent makes a move that affects no payoff, and nothing is claimed
about it.

| Declaration | Statement in words | Label |
|---|---|---|
| `play`, `val`, `Deviation`, `IsSPE`, `OneShot` | Play from a history; continuation payoff; a deviation at a player's own histories; subgame perfection (any deviation, at every history); no profitable one-shot deviation. | DEFINITION |
| `play_congr`, `play_prefix`, `val_succ`, `val_update`, `OneShot.apply` | Play from `h` depends only on longer histories; play extends `h`; one step of play; a one-shot deviation is worth the continuation after the deviating move. | PROVED |
| `oneShot_iff` | A profile is subgame perfect iff no one-shot deviation is profitable. | BRIDGE |
| `Pl`, `Payoffs`, `turn`, `stage`, `incTotal`, `entTotal`, `u`, `accommodate`, `rep` | The chain store as such a game. | DEFINITION |
| `getD_mid`, `incTotal_append`, `incTotal_pair`, `entTotal_at`, `rep_length`, `play_acc_even`, `play_acc_odd`, `incTotal_rep` | Bookkeeping for the encoding. | PROVED |
| `chain_store_spe` | On the standard definition, if `pFight < pAcc` and `0 < eAcc`: in every subgame-perfect profile, at every entrant history, the entrant enters and the incumbent, after entry, accommodates. | BRIDGE |
| `accommodate_isSPE` | If `pFight ≤ pAcc` and `0 ≤ eAcc`, always entering and always accommodating is subgame perfect. | PROVED |

## 21. The Kreps–Wilson equilibrium (`Signalling.Games.KrepsWilsonEq`)

The game of section 17. Entrant: enter if `p < b^k`, with probability `1 − 1/a` at `p = b^k`, stay
out above. Normal incumbent: accommodate in the last round; with `k ≥ 2` fight for sure if
`p ≥ b^(k−1)`, otherwise fight with probability `β(p, b^(k−1))`. Beliefs: unchanged after "out",
`0` after an accommodation, Bayes' rule on the profile's own fighting probability after a fight;
at belief `0` a fight has probability `0` and the posterior is specified as `0`.

Not formalised: tremble-consistency of that off-path belief; the identification of the recursions
`V` and `W` with expectations over an explicit extensive-form tree; the entrants' strategies
depend on the history only through `(k, p)`.

| Declaration | Statement in words | Label |
|---|---|---|
| `βs`, `εs`, `postF`, `V`, `QF`, `QA`, `Out`, `W` | The profile; the belief after a fight (Bayes on the profile); the normal type's value; continuation values after entry; the value of an arbitrary history-dependent deviation. | DEFINITION |
| `βs_one`, `βs_succ_succ` | Unfoldings of `βs`: no fighting in the last round; with `k ≥ 2` rounds left, fight for sure at `p ≥ b^(k−1)`, else with probability `β(p, b^(k−1))`. | DEFINITION |
| `βs_mem`, `εs_mem`, `εs_pos_iff`, `εs_lt_one_iff`, `postFight_mem`, `postF_mem` | The profile's probabilities are probabilities, and when entry has positive probability. | PROVED |
| `postF_closed` | On path the posterior after a fight is `p` (fighting for sure) or `b^(k−1)` (mixing). | PROVED |
| `entry_branch` | Below the threshold `b^m`, the fight term `βs · (−1 + V(postF))` of the value recursion is `0`. | PROVED |
| `V_facts` | The normal type's value is `0` below `b^k`, `1` at `b^k`, at least `a` above. | PROVED |
| `incumbent_support` | At every post-entry node, including those reached with probability `0`, the normal type puts weight only on best continuations. | BRIDGE |
| `mix_le`, `post_le` | A mixture on best options beats any other; the post-entry step. | PROVED |
| `incumbent_optimal`, `postEntry_optimal` | No behavioural deviation depending arbitrarily on the public history beats the profile, from any state or any post-entry node. | BRIDGE |
| `fightProb_βs` | The fight probability the belief and the profile imply is `kwFight` of section 17. | PROVED |
| `entrant_best_reply` | Each entrant best-replies to that fight probability. | BRIDGE |
| `normal_fights_early` | With `k ≥ 2` rounds left and `p ≥ b^(k−1)` the normal type fights for sure. | PROVED |
| `entry_prob_pos_iff` | From prior `μ`, entry has positive probability exactly in the final `⌊log μ / log b⌋` rounds. This differs from `K` of section 17 by one exactly when `log μ / log b` is an integer `j ≥ 1` (`μ = b^j`), where the entrant is indifferent and mixes. | PROVED |

## 22. The Stackelberg premise for finite stage games (`Signalling.Games.StackelbergReply`)

Finite action sets, a pure commitment action `a*`, a strict best reply `b*` to it with gap `g > 0`,
short-run payoffs bounded by `M`. The short-run player's predicted distribution is built from the
belief and the normal type's mixed action.

| Declaration | Statement in words | Label |
|---|---|---|
| `predDist`, `expU`, `IsBR` | Predicted distribution; expected payoff; best reply. | DEFINITION |
| `predDist_self`, `predDist_dist` | Its mass on `a*` is the prediction `pred` of section 18; it is a distribution. | PROVED |
| `strict_reply` | If the predicted mass on `a*` exceeds `1 − ε` and `ε (g + 2M) < g`, the only best reply is `b*`. | PROVED |
| `stackelberg_premise` | Hence `StackelbergPremise` holds with `v` the payoff of `a*` against its strict best reply (not shown to be the Stackelberg payoff). | BRIDGE |
| `payoff_bound_stage` | Section 18's bound, with `StackelbergPremise` discharged under a strict reply gap `g`, `|u₂| ≤ M`, `ε (g + 2M) < g`, and a best reply in every period. | BRIDGE |

## 23. Reputations under imperfect monitoring (`Signalling.Games.ImperfectMonitoring`)

Source: M. W. Cripps, G. J. Mailath & L. Samuelson, *Imperfect monitoring and impermanent
reputations*, Econometrica 72 (2004), 407–432. Two public signals; the normal type's
good-signal probability may depend on the history in any way. Probabilities are under the
normal type's play. Weaker than the published result: in probability rather than almost surely;
the normal type's signal distribution must differ from the commitment type's by `η > 0` at every
history, which is stronger than "does not always play the commitment action"; two signals.

| Declaration | Statement in words | Label |
|---|---|---|
| `post`, `S`, `Pr`, `bhatt` | Belief from the likelihood ratio; expected root of the final ratio; probability the final belief is at least `δ`; the Bhattacharyya coefficient. | DEFINITION |
| `post_step` | Multiplying the ratio by `q*/q` is the Bayes update. | PROVED |
| `mul_sqrt_ratio` | For `x, L ≥ 0`: `x √(L c / x) = √L √(x c)` (the algebraic step in the expectation of `√L`). | PROVED |
| `bhatt_le` | For `x, y ∈ [0, 1]`: `bhatt x y ≤ 1 − (x − y)²/8`. | PROVED |
| `S_le`, `Pr_nonneg`, `Pr_le` | `S n ≤ κ^n √L`; Markov's inequality on `√L`. | PROVED |
| `reputation_vanishes` | The probability that the belief in the commitment type is still at least `δ` after `T` signals is at most `(1 − η²/8)^T / √c`, with `c = δ(1 − μ₀)/(μ₀(1 − δ))`, and tends to `0`. | PROVED-WEAKER |
| (reading) | A reputation is temporary unless it is maintained by behaviour the commitment type would show. | THESIS |
