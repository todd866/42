# Bargaining, attrition and cheap talk: what is proved in Lean

Modules under `lean/Signalling/Games/`, imported by `Signalling.Games` and listed in
`exportedModules` in `lean/FortyTwoAudit.lean`. Each module ends in `#print axioms` lines; its
main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

Labels as in `HIGHD_GAMES.md`: BRIDGE (a classical result, re-proved in Lean in the exact model
stated) / PROVED / PROVED-WEAKER / CONDITIONAL / DEFINITION / ILLUSTRATION / NAMED PREMISE /
THESIS. Lemmas marked "Auxiliary step" in the source are PROVED intermediate steps and are not
listed here.

## 1. Rubinstein bargaining: the subgame-perfect equilibrium is unique (`Signalling.Games.RubinsteinSPE`)

Sources: A. Rubinstein, *Perfect equilibrium in a bargaining model*, Econometrica 50 (1982),
97–109; A. Shaked & J. Sutton, *Involuntary unemployment as a perfect equilibrium in a
bargaining model*, Econometrica 52 (1984), 1351–1364 [verify: the sup/inf argument].

Model: two players split a surplus of `1`; player `false` proposes at even-length histories of
rejected offers, player `true` at odd ones; agreement after `k` rejections is worth `δᵢᵏ` times
the share, perpetual disagreement `0`, with `0 < δᵢ < 1`. A profile is any pair of maps from
histories to offers and from (history, offer) to accept/reject: all pure strategies, depending
on the whole history. Payoffs on the infinite horizon are defined as the supremum of the
payoffs of the truncated games (`U = ⨆ n, Un n`). Subgame perfection (`IsSPE`) asks that no
player gains, at any proposal or response node, from a deviation at any number of its own nodes.

The existing module `Signalling.Games.Rubinstein` characterises the stationary profile only and
leaves Rubinstein's theorem unproved; this module proves it on the game. The one-shot deviation
principle of `Signalling.Games.OneShot` covers finite horizons only, so it is not used here.

| Declaration | Statement | Label |
|---|---|---|
| `IsSPE` | No profitable deviation at any node, by deviations at any set of the deviator's nodes. | DEFINITION |
| `stationary` | Proposer asks `xs p = (1 − δ_q)/(1 − δ_p δ_q)`; responder accepts iff left at least `δ_q xs q`. | DEFINITION |
| `U_eq` | The payoff at a proposal node equals the payoff at the response node its offer creates. | PROVED |
| `lower`, `upper` | In an SPE the proposer's payoff lies between `1 − δ_q M_q` and `1 − δ_q m_q` (sup and inf of the other's proposer payoffs). | PROVED |
| `spe_value` | In every SPE, at every history, the proposer's payoff is `xs p`; the first proposer gets `(1 − δ₂)/(1 − δ₁δ₂)`. | BRIDGE |
| `spe_offer`, `spe_acc` | Every SPE makes the offer `xs p`, which is accepted, and responds as `stationary` does. | PROVED |
| `spe_unique` | The SPE is unique: `σ = stationary δ`. | BRIDGE |
| `stationary_isSPE` | `stationary` is subgame perfect (existence). | BRIDGE |
| `x1_strictMono_left`, `x1_strictAnti_right` | The first proposer's share rises with its own patience and falls with the other's. | BRIDGE |
| `xs_false_eq_x1` | `xs δ false = x1 (δ false) (δ true)` by definition. | DEFINITION |
| `x1_equal`, `x1_equal_tendsto` | With equal discounting the first proposer gets `1/(1 + δ)`, which tends to `1/2` as `δ → 1`. | BRIDGE |

## 2. The war of attrition (`Signalling.Games.WarOfAttrition`)

Sources: J. Maynard Smith, *The theory of games and the evolution of animal conflicts*, J.
Theor. Biol. 47 (1974), 209–221; D. T. Bishop & C. Cannings, *A generalized war of
attrition*, J. Theor. Biol. 70 (1978), 85–124 [verify: volume and pages].

Model: two contestants for a prize `V > 0`, each paying `c > 0` per unit time; the one who
persists longer wins. Against an opponent whose continuous survival function is `G`, persisting
until `t` earns `pay V c G t = V (1 − G t) − c ∫₀ᵗ G`. That formula is the definition used; its
derivation from the opponent's distribution is not formalised.

| Declaration | Statement | Label |
|---|---|---|
| `pay`, `expG` | The payoff above; the exponential survival function `exp(−(c/V) t)`. | DEFINITION |
| `exp_equalizer` | Against the exponential strategy every persistence time earns `0`. | BRIDGE |
| `expected_payoff_zero` | So does every mixed strategy, the exponential included: the prize is fully dissipated. | BRIDGE |
| `exp_mean` | The exponential persistence time has mean `V/c`. | PROVED |
| `equalizer_unique` | [verify: attribution of this step] A continuous survival function with `G 0 = 1` against which all persistence times earn the same payoff is the exponential one. | BRIDGE |
| `beats_pure_mutant` | Against every pure-time mutant `s ≥ 0`, the exponential strategy does strictly better than the mutant does against itself: `V(2e^{−cs/V} − 1) > V/2 − cs`. (The Lean inequality holds for every real `s`; only `s ≥ 0` is a persistence time.) | PROVED-WEAKER |

Scope: the symmetric ESS claim is PROVED-WEAKER. Stability against mixed mutants and the
exclusion of atoms in an equilibrium strategy are not formalised.

Contrast with the all-pay auction. In an all-pay auction, where bids (for instance competitive
gifts) are paid in full, the symmetric equilibrium also dissipates the whole prize. The war of
attrition is the timed version of the same contest: the loser pays only up to the moment it
quits, and the winner pays for the loser's time, not its own plan. The rent is dissipated in
both; what differs is who pays what and when.

## 3. Cheap talk, uniform-quadratic case (`Signalling.Games.CrawfordSobel`)

Source: V. P. Crawford & J. Sobel, *Strategic information transmission*, Econometrica 50
(1982), 1431–1451.

The module was already in place with the partition characterisation and the bound
`maxIntervals b = ⌈−1/2 + ½√(1 + 2/b)⌉₊` (`partitionEq_exists_iff_le_max`, BRIDGE-grade; the module predates this
branch and labels it PROVED). This round adds:

| Declaration | Statement | Label |
|---|---|---|
| `informative_iff` | A partition equilibrium with at least two intervals exists iff `b < 1/4`. (A one-interval equilibrium exists for every `b > 0` by `partitionEq_exists_iff` at `N = 1`; that `N = 0` is impossible is not stated.) | BRIDGE |
| `two_le_maxIntervals_iff` | `maxIntervals b ≥ 2 ↔ b < 1/4`. | BRIDGE |

Scope: partition equilibria only. That every equilibrium is partitional (Crawford and Sobel's
Theorem 1 [verify]) is not formalised.

## 4. The outside-option principle (`Signalling.Games.OutsideOption`)

Source: K. Binmore, A. Shaked & J. Sutton, *An outside option experiment*, Q. J. Econ. 104
(1989), 753–770 [verify].

Model: Rubinstein's game in which player 2, when responding, may take an option worth `w` that
ends the game. Only the stationary one-shot conditions (`IsStationaryEqW`) are used, as in
`Signalling.Games.Rubinstein`.

| Declaration | Statement | Label |
|---|---|---|
| `IsStationaryEqW` | `x₁ = 1 − max w (δ₂ x₂)`, `x₂ = 1 − δ₁ x₁`. | DEFINITION |
| `outside_option_principle` | The conditions have one solution; player 1's share is `min x* (1 − w)`, with `x*` the Rubinstein share. | PROVED-WEAKER |
| `option_irrelevant_iff` | The option leaves the split unchanged iff `w ≤ 1 − x*`, player 2's Rubinstein share as responder. | PROVED-WEAKER |

The weaker label: the derivation of the stationary conditions from subgame perfection of the
game with the option is not formalised (the method of `RubinsteinSPE` would apply).

Link to the reputation modules: a threat moves the outcome only when carrying it out is in the
threatener's interest at the moment it would be carried out. Walking away to an option worth
less than the Rubinstein share is not, and the split ignores it; in the chain-store and
Kreps–Wilson modules, fighting entry is likewise only credible where the continuation makes it
a best reply.
