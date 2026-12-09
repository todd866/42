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
best replies); that reduction is not formalised. The probability of no pure equilibrium (limit
`1/e` for two players) is not formalised.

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
