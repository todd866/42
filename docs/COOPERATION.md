# Human cooperation: what is proved in Lean

Modules under `lean/Signalling/Games/`, all imported by `Signalling.Games` and listed in
`exportedModules` in `lean/FortyTwoAudit.lean`. Each module ends in `#print axioms` lines;
its main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

The players are individual people. A group in the group-selection model is a set of
individuals whose payoffs are pooled; it is not itself an agent.

Labels: BRIDGE (a classical result, re-proved in Lean in the exact model stated) / PROVED (a
new statement) / PROVED-WEAKER (what is missing is stated) / CONDITIONAL / DEFINITION /
ILLUSTRATION / NAMED PREMISE / THESIS.

Every model uses the donation game: a cooperator pays `c > 0` and its partner receives `b`.

## 1. Kin selection, direct and indirect reciprocity (`Signalling.Games.CooperationRules`)

Source: M. A. Nowak, *Five rules for the evolution of cooperation*, Science 314 (2006),
1560–1563. Each of the three rules is exact in the model given here.

| Declaration | Statement in words | Label |
|---|---|---|
| `kinC`, `kinD` | Payoffs when the partner shares the focal strategy with probability `r` and is otherwise random from a population with cooperator frequency `x`. | DEFINITION |
| `kin_favoured_iff` | Cooperators earn strictly more than defectors at every frequency `x ∈ [0, 1]` iff `r > c/b` (Hamilton's rule, assortment form). | BRIDGE |
| `Move`, `MemOne`, `TFT`, `ALLD`, `play`, `stage`, `V` | Memory-one strategies, the moves they generate, and expected payoff when round `t` is reached with probability `w^t`. | DEFINITION |
| `play_TFT_TFT`, `play_ALLD_TFT`, `play_TFT_ALLD`, `tsum_first` | The generated move sequences (by induction on rounds); a sum supported on round `0`. | PROVED |
| `play_ALLD_fst`, `play_ALLD_snd`, `play_ALLD_ALLD` | Always-defect's moves are `D` in every round (unpacking `play`). | ILLUSTRATION |
| `V_TFT_TFT`, `V_ALLD_TFT`, `V_TFT_ALLD`, `V_ALLD_ALLD` | Payoffs `(b − c)/(1 − w)`, `b`, `−c`, `0`. | BRIDGE |
| `IsESSAgainst` | Maynard Smith's two conditions for stability against one mutant strategy. | DEFINITION |
| `tft_ess_iff` | With `0 ≤ w < 1`, `0 < c`, `0 < b`: tit-for-tat is evolutionarily stable against always-defect iff `w > c/b`. | BRIDGE |
| `alld_strict` | Always-defect is a strict Nash equilibrium against tit-for-tat for every `w`. So the two are alternative stable states only when `w > c/b`. | BRIDGE |
| `discPay`, `alldPay` | Per-round payoffs when discriminators help everyone except defectors whose reputation they know (probability `q`). | DEFINITION |
| `disc_stable_iff` | A population of discriminators does strictly better than a rare defector iff `q > c/b`. The payoffs assume discriminators are always seen as good, so refusing a known defector costs them nothing; that holds under standing-type norms and fails under image scoring (section 5). | BRIDGE |

## 2. Network reciprocity on a line (`Signalling.Games.NetworkReciprocity`)

Source: H. Ohtsuki, C. Hauert, E. Lieberman & M. A. Nowak, *A simple rule for the evolution of
cooperation on graphs and social networks*, Nature 441 (2006), 502–505. Nowak's `b/c > k` is
a pair approximation under weak selection; it is not an exact theorem about a graph, and it is
not proved here. What is proved is an exact deterministic statement for `k = 2`.

Model: individuals on the integers, each with two neighbours; a cooperator pays `c` per neighbour
and each neighbour gets `b`; when an individual dies, its site copies the neighbour with the
strictly higher payoff (a tie keeps the strategy). Start from a block of `L ≥ 3` cooperators at
sites `0, …, L − 1`. Both theorems are about the block's right edge; the left edge is the mirror
image and is not stated separately. For `c > 0`, `b > 2c` is `b/c > 2`.

| Declaration | Statement in words | Label |
|---|---|---|
| `pay`, `update`, `block` | Payoffs, death–birth imitation of the best neighbour, the block configuration. | DEFINITION |
| `block_true`, `block_false_ge` | Sites `0 ≤ i < L` are in the block; sites `i ≥ L` are not (unpacking `block`). | ILLUSTRATION |
| `defector_converts_iff` | The defector at site `L` becomes a cooperator iff `b > 2c`. | PROVED |
| `cooperator_reverts_iff` | The cooperator at site `L − 1` becomes a defector iff `b < 2c`. | PROVED |

## 3. Group selection: the exact two-level condition (`Signalling.Games.GroupSelection`)

Sources: G. R. Price, Ann. Hum. Genet. 35 (1972), 485–490; W. D. Hamilton (1975), in
*Biosocial Anthropology*; A. Traulsen & M. A. Nowak, Proc. Natl. Acad. Sci. USA 103 (2006),
10952–10955. Nowak's `b/c > 1 + n/m` is a weak-selection, rare-splitting
approximation from fixation probabilities; it is not proved here. What is proved is the exact
one-generation Price decomposition for the donation game in groups.

Model: `m` groups of `n ≥ 2` individuals; a cooperator pays `c` and its benefit `b` is shared
among the other `n − 1` members of its group; reproduction is proportional to fitness
`w₀ + payoff` over the whole population.

| Declaration | Statement in words | Label |
|---|---|---|
| `WC`, `WD`, `p`, `pbar`, `varB`, `varW`, `coopFit`, `totFit`, `Wbar`, `pNext` | Fitnesses, group shares, between-group variance, mean within-group variance, next-generation frequency. | DEFINITION |
| `within_group_defectors_win` | In every group a defector's fitness exceeds a cooperator's by `c + b/(n − 1)`. | BRIDGE |
| `group_mean_fitness` | A group's mean fitness is `w₀ + (b − c) p_g`. | BRIDGE |
| `coopFit_eq`, `totFit_eq` | Closed forms of the totals. | PROVED |
| `price_identity` | `Cov(W, z) = (b − c) Var_between(p) − (c + b/(n − 1)) E[p(1 − p)]`. | BRIDGE |
| `cooperation_increases_iff` | With positive mean fitness, `pbar < pNext` iff `(c + b/(n − 1)) E[p(1 − p)] < (b − c) Var_between(p)`. `pNext` is total cooperator fitness over total fitness; it is the next-generation frequency when `j g ≤ n` and individual fitnesses are non-negative, which the theorem does not assume. | BRIDGE |
| `cooperation_increases_witness` | Two groups of two (all-C, all-D), `w₀ = 1`, `b = 2`, `c = 1`: the hypothesis holds and cooperation rises. | PROVED |

## 4. Public goods with altruistic punishment (`Signalling.Games.PublicGoods`)

Sources: E. Fehr & S. Gächter, *Altruistic punishment in humans*, Nature 415 (2002), 137–140;
R. Boyd, H. Gintis, S. Bowles & P. J. Richerson, *The evolution of altruistic punishment*,
Proc. Natl. Acad. Sci. USA 100 (2003), 3531–3535; T. Yamagishi, J. Pers. Soc.
Psychol. 51 (1986), 110–116.

Model: `n` individuals choose `D`, `C` (contribute `γ > 0`) or `P` (contribute and punish);
the pot is multiplied by `r` and shared among all `n`; a punisher pays `k` per defector, a
defector loses `p` per punisher.

| Declaration | Statement in words | Label |
|---|---|---|
| `Strat`, `others`, `pay`, `IsNash` | Strategies, counts among the others, payoffs, Nash equilibrium. | DEFINITION |
| `others_update`, `pay_update`, `others_allP` | A switch by `i` leaves the others' counts unchanged; payoff after a switch; counts when all punish. | PROVED |
| `freeRide_dominant` | With `r < n`, `k ≥ 0` and no punisher among the others, defecting earns strictly more than contributing or punishing. | BRIDGE |
| `contribute_beats_defect_iff` | Switching from `D` to `C` strictly pays iff `p · (punishers among the others) > (1 − r/n) γ`. | BRIDGE |
| `secondOrder_freeRider` | Switching from `P` to `C` gains exactly `k · (defectors among the others)`: punishing never pays and costs whenever `k > 0` and someone defects. | BRIDGE |
| `allPunish_nash_iff` | Everyone punishing is a Nash equilibrium iff `(1 − r/n) γ ≤ p (n − 1)`. | BRIDGE |
| `allPunish_C_eq_P` | When everyone punishes, a switch from `P` to `C` leaves the switcher's payoff unchanged, whatever the threshold, so the equilibrium is weak. | PROVED |

## 5. Indirect reciprocity: image scoring and standing (`Signalling.Games.IndirectReciprocity`)

Sources: M. A. Nowak & K. Sigmund, Nature 393 (1998), 573–577; O. Leimar & P. Hammerstein,
Proc. R. Soc. Lond. B 268 (2001), 745–753; H. Ohtsuki & Y. Iwasa, J. Theor. Biol. 231 (2004),
107–120. The leading-eight classification is not formalised; one small piece is.

| Declaration | Statement in words | Label |
|---|---|---|
| `Act`, `Norm`, `imageScoring`, `standing`, `sternJudging`, `disc`, `allc`, `KeyProperties`, `twoRound` | Actions, second-order assessment norms, action rules, the three key assessment properties, the two-round payoff. | DEFINITION |
| `imageScoring_punishes_justified_refusal` | Under image scoring a discriminator who refuses a bad recipient becomes bad (unpacking the norm). | ILLUSTRATION |
| `standing_rewards_justified_refusal` | Under standing it stays good (unpacking the norm). | ILLUSTRATION |
| `secondOrder_key_properties_iff` | Of the sixteen second-order norms, exactly standing and stern judging assess helping a good recipient as good, refusing a good recipient as bad, and refusing a bad recipient as good. | PROVED |
| `imageScoring_allc_beats_disc` | Under image scoring, after a bad recipient, the unconditional helper earns `b − c` and the discriminator `0`; with `c < b` the helper does strictly better. | BRIDGE |
| `standing_disc_beats_allc` | Under standing, the discriminator earns `b` and the unconditional helper `b − c`; with `c > 0` the discriminator does strictly better. | BRIDGE |
| `justified_refusal_disc_ge` | Under any norm that assesses refusing a bad recipient as good (standing, stern judging), the discriminator does at least as well as the unconditional helper against every recipient, and strictly better against a bad one, when `b ≥ 0` and `c > 0`. | PROVED |
| `good_recipient_tie` | Facing a good recipient the two earn the same under every norm (unpacking `twoRound`). | ILLUSTRATION |

## Reading

Author's reading (THESIS, not proved here): every mechanism above works by making an
individual's future payoffs depend on a record others keep of it (relatedness, repeated
encounters, reputation, neighbourhood, group membership, punishment). Cooperation is
sustained by what is recorded and priced, not by what the individual privately is.
