# Selectorate theory in Lean 4

Lean library: [`lean/Anthro/Selectorate/`](../lean/Anthro/Selectorate/), aggregator
[`lean/Anthro/Selectorate.lean`](../lean/Anthro/Selectorate.lean). Namespaces
`Unification.Anthro.Selectorate.{Core, Loyalty, Survival, Handbook, Forecast}`. Build with
`cd lean && lake build Anthro.Selectorate`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms. Every
module is listed in `exportedModules` in `lean/FortyTwoAudit.lean`.

Scope: the actors are persons. A leader (she) is kept in office by a winning coalition of `W`
persons drawn from a selectorate of `S` persons; a challenger is another person. "The state" is
never an agent. The models are stylised one-period readings of the selectorate argument, not the
book's dynamic game.

## Sources

* B. Bueno de Mesquita, A. Smith, R. M. Siverson and J. D. Morrow (2003), *The Logic of Political
  Survival*, MIT Press, doi 10.7551/mitpress/4292.001.0001.
* B. Bueno de Mesquita, J. D. Morrow, R. M. Siverson and A. Smith (2002), "Political
  institutions, policy choice and the survival of leaders", *British Journal of Political
  Science* 32(4):559–590, doi 10.1017/S0007123402000236.
* B. Bueno de Mesquita, J. D. Morrow, R. M. Siverson and A. Smith (1999), "An institutional
  explanation of the democratic peace", *American Political Science Review* 93(4):791–807,
  doi 10.2307/2586113.
* B. Bueno de Mesquita and A. Smith (2011), *The Dictator's Handbook: Why Bad Behavior Is Almost
  Always Good Politics*, PublicAffairs, ISBN 978-1-61039-044-6 [verify].
* B. Bueno de Mesquita (2011), "A new model for predicting policy choices", *Conflict Management
  and Peace Science* 28(1):65–87, doi 10.1177/0738894210388127.
* B. Bueno de Mesquita (1984), "Forecasting policy decisions: an expected utility approach",
  *PS* 17(2):226–236, doi 10.2307/418786 (title shortened here).
* D. Black (1948), "On the rationale of group decision-making", *Journal of Political Economy*
  56(1):23–34, doi 10.1086/256633.
* M. Olson (1993), "Dictatorship, democracy, and development", *American Political Science
  Review* 87(3):567–576, doi 10.2307/2938736 (via `Anthro.States.Olson`).

DOIs checked against Crossref on 9 Dec 2026. The Handbook has no DOI; its ISBN is unverified.

## Status legend

* **PROVED**: the Lean statement is the claim in the row. A model-specific result in the spirit
  of a published one carries "cf." that source.
* **BRIDGE**: the Lean statement is a classical result, stated faithfully and re-proved here.
* **PROVED-WEAKER**: a special case or weaker form of a published result; the row says what is
  missing.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept, or arithmetic unfolding one; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.

---

## 1. The leader's mix of public and private goods (`Core.lean`)

The leader spends `M` on her coalition. A unit of public good costs `p > 0` and is worth one unit
to every person; the rest is split as private goods over the `W` members. A member's welfare is
`g + (M - p·g)/W`. A dollar buys each member `1/p` as public goods and `1/W` as private goods.

| Claim | Declaration | Status |
|---|---|---|
| Member welfare (general value `v` and linear), feasible mixes, unique optimum | `welfareV`, `memberWelfare`, `Feasible`, `IsUniqueMax` | DEFINITION |
| Welfare differences are `(g - g')·(1 - p/W)` | `memberWelfare_sub` | DEFINITION (algebra) |
| For `p, W, M > 0`: all-private is the unique optimal mix iff the private value of a dollar per member exceeds its public value, `1/p < 1/W` | `allPrivate_uniqueMax_iff` | PROVED (cf. Bueno de Mesquita et al. 2003) |
| All-public (`g = M/p`) is the unique optimal mix iff `1/W < 1/p` | `allPublic_uniqueMax_iff` | PROVED |
| At `W = p` every feasible mix gives the same welfare | `all_mixes_tie` | PROVED |
| **Exact threshold `W* = p`**: the unique optimum spends share `0` on public goods for `W < p`, share `1` for `W > p`, and there is no unique optimum at `W = p` | `publicShare_threshold` | PROVED |
| **Larger coalitions buy weakly more public goods, for any value function `v`**: for `0 < W₁ < W₂`, any optimal level at `W₁` is at most any optimal level at `W₂` | `optimal_public_mono` | PROVED (monotone comparative statics; cf. Bueno de Mesquita et al. 2003) |

Correction: with linear value the public share does not rise gradually. It is a step from `0` to
`1` at `W* = p`. The gradual rise needs a concave value of public goods; `optimal_public_mono`
gives the weak monotonicity for every value function.

## 2. The loyalty norm and the leader's slack (`Loyalty.lean`)

| Claim | Declaration | Status |
|---|---|---|
| Number of `W`-member coalitions of `Fin S` containing selector `i` | `inclusionCount` | DEFINITION |
| That number is `C(S-1, W-1)` (for `W ≥ 1`) | `inclusionCount_eq` | PROVED |
| **Inclusion chance**: for `1 ≤ W ≤ S`, the share of `W`-member coalitions containing a given selector is `W/S` | `inclusion_prob` | PROVED |
| Defection lottery: `π·(x_C + g_C) + (1 - π)·g_C`; with `π = W/S` it equals `(W/S)·x_C + g_C` | `defectValue`, `defectValue_eq` | DEFINITION |
| Loyalty: defection value at most the incumbent's offer `x_I + g_I` | `Loyal` | DEFINITION |
| Loyal iff the underpayment `x_C - x_I` is at most `(1 - W/S)·x_C + (g_I - g_C)` | `loyal_iff_margin` | DEFINITION (rearrangement) |
| **Exact underpayment margin**: with equal public goods, `(1 - W/S)·x_C` is the greatest underpayment a loyal member accepts; for `x_C > 0` a smaller ratio gives a strictly larger margin | `underpayment_margin` | PROVED |
| For `0 < W < S`, `x_C > 0`: a member paid `(W/S)·x_C < x_C` stays loyal | `loyal_while_underpaid` | PROVED |
| **Minimal loyalty payment**: with equal public goods the least loyal private payment is `(W/S)·x_C` | `minimal_payment` | PROVED |
| Challenger's affordable promises with budget `R` | `ChallengerFeasible` | DEFINITION |
| **Challenger's best promise**: for `p, W > 0`, `W ≤ S`, `R ≥ 0`, the greatest defection value is `R / min S p`, attained | `challenger_best_offer` | PROVED |
| **Incumbent's least cost** of welfare `V ≥ 0` per member: `min p W · V` | `incumbent_min_cost` | PROVED |
| Least loyalty cost `min p W · R / min S p`; slack `R - loyaltyCost` | `loyaltyCost`, `slack` | DEFINITION |
| **Least cost of loyalty**: the least spending that keeps every member loyal against every affordable promise of a challenger with the same `R` is `loyaltyCost p W S R` | `min_loyalty_cost` | PROVED |
| `0 ≤ slack ≤ R` when `0 < p`, `0 < W ≤ S`, `0 ≤ R` | `slack_bounds` | PROVED |
| Private-goods regime `W ≤ S ≤ p`: loyalty cost `R·(W/S)`, slack `R·(1 - W/S)` | `slack_private_regime` | PROVED |
| **Slack strictly decreasing in `W/S`** (same `R > 0`, both leaders in the private-goods regime) | `slack_strictAnti_ratio` | PROVED |
| In any regime, for `0 < p` and `0 ≤ R` (and positivity of `S`, `W`, `S₁` as the statements require), slack weakly falls with `W` and weakly rises with `S` | `slack_anti_W`, `slack_mono_S` | PROVED |
| Slack is not a function of `W/S` alone: with `p = 10`, `R = 1`, `(W, S) = (1, 2)` and `(10, 20)` give slack `1/2` and `0` | `slack_not_ratio_function` | ILLUSTRATION |

NAMED PREMISE (one-shot loyalty): the member compares one incumbent offer with one challenger
promise. In the book the `W/S` inclusion chance weights the continuation of an infinite-horizon
game with discounting; neither is modelled. The `W/S` itself is derived (`inclusion_prob`) from the
premise that the challenger's coalition is a uniformly chosen `W`-subset.

Correction: "slack is decreasing in `W/S`" holds as stated only in the private-goods regime
`W ≤ S ≤ p`. Once a challenger may promise public goods, slack depends on `W` and `S` separately;
it is monotone in each (`slack_anti_W`, `slack_mono_S`) but not a function of the ratio.

## 3. Survival in office (`Survival.lean`)

NAMED PREMISES of the challenger model:

* **Challenger's promise**: each period a challenger promises out of the full potential revenue
  `R`; the incumbent keeps her coalition iff she can pay `loyaltyCost p W S R`.
* **Revenue shock**: realised revenue is `ρ·R` with `ρ` uniform on `[0, 1]` (Lebesgue measure).
* **Independent periods**: tenure (periods in office, counting the period of removal) is geometric,
  `P(T = n + 1) = qⁿ·(1 - q)`.

Without the shock the model gives no survival difference: by `slack_bounds` every leader with
`W ≤ S` can always pay the loyalty cost. The comparison below comes from the shock premise.

| Claim | Declaration | Status |
|---|---|---|
| Cost share, survival event, survival probability (Lebesgue measure of the event), expected tenure (mean of the geometric law) | `costShare`, `survivalEvent`, `survivalProb`, `expectedTenure` | DEFINITION |
| `loyaltyCost = R · costShare` (algebra) | `loyaltyCost_eq_mul` | DEFINITION (unfolds and rearranges) |
| `0 ≤ costShare ≤ 1`; event is `[costShare, 1]` | `costShare_bounds`, `survivalEvent_eq` | PROVED |
| **Survival probability** `= 1 - min p W / min S p` = slack per unit of revenue | `survivalProb_eq` | CONDITIONAL (challenger's promise, revenue shock) |
| Mean of the geometric law: `expectedTenure q = 1/(1 - q)` for `0 ≤ q < 1` | `expectedTenure_eq` | BRIDGE (mean of a geometric distribution) |
| Private-goods regime `0 < W ≤ S ≤ p`: survival probability `1 - W/S`, expected tenure exactly `S/W` periods | `survival_private_regime` | CONDITIONAL (all three premises) |
| **Small `W/S` survives longer**: same `R > 0` and `p`, both in the private-goods regime, `W₁/S₁ < W₂/S₂` ⇒ strictly higher survival probability and strictly longer expected tenure | `small_ratio_survives_longer` | CONDITIONAL (all three premises; cf. Bueno de Mesquita et al. 2002, 2003) |
| Any regime, same `R`: survival weakly falls with `W`, weakly rises with `S` | `survival_anti_W`, `survival_mono_S` | CONDITIONAL (challenger's promise, revenue shock) |
| Boundary `0 < p ≤ W ≤ S`: loyalty cost is all of `R`, survival probability `0`, expected tenure one period | `large_coalition_no_survival` | CONDITIONAL (all three premises) |
| "Bad policy is good politics": leaders who supply few public goods last longer *because* their policy serves few people | — | THESIS |

## 4. Rules of thumb as exact corollaries (`Handbook.lean`)

| Claim | Declaration | Status |
|---|---|---|
| Least loyalty cost weakly increasing in coalition size | `loyaltyCost_mono_W` | PROVED |
| Slack is linear in revenue | `slack_linear` | DEFINITION (algebra) |
| **Keep the coalition small**: in the participation game of `Power.ReverseDominance` (`E ≥ 0`, `e > 0`, `c > 0`), a stable winning coalition has exactly `kmin` members (via `stable_winning_eq_kmin`), and no winning size has a lower least loyalty cost | `rule1_keep_coalition_small` | CONDITIONAL (NAMED PREMISE: the dominant's strength `E` in that game is re-read as the strength the leader's coalition must exceed) |
| **Prefer replaceable members**: for `W > 0`, `x_C > 0`, `0 < S₁ < S₂`, the least loyal payment with selectorate `S₂` is strictly below that with `S₁` | `rule2_replaceable_members` | PROVED |
| **Take money from the people**: with Olson's stationary revenue `A·t·(1 - t)^ε`, the leader's slack at any `t ∈ [0, 1]` is at most her slack at `1/(1 + ε)`, for every `0 < W ≤ S` | `rule3_take_money` | PROVED (via `States.Olson.stationary_tax_max`) |
| **Pay the essentials just enough**: least loyal private payment `(W/S)·x_C`; challenger's best promise `R / min S p`; least total loyalty spending `min p W · R / min S p` | `rule4_pay_just_enough` | PROVED (conjunction of `minimal_payment`, `challenger_best_offer`, `min_loyalty_cost`) |
| The rules describe how leaders do or should behave | — | THESIS |

Correction to rule 3: in this combination there is no trade-off between extraction and
coalition size in the tax rate. Slack is a nonnegative multiple of revenue, so it is maximised
at the revenue-maximising rate `1/(1 + ε)`; if that multiple is 0 (for instance `0 < p ≤ W ≤ S`,
`large_coalition_no_survival`), every tax rate gives slack 0. The theorem says slack at `t` is at
most slack at `1/(1 + ε)`; it does not say the leader chooses that rate.

## 5. Forecasting: the weighted median (`Forecast.lean`)

Actors (persons, or groups of persons) sit on a policy line at `x i` with capability `c i ≥ 0`
and salience `s i ≥ 0`. In a pairwise challenge between positions `y` and `z`, actors strictly
closer to `y` back it with weight `c i · s i`; equidistant actors abstain.

| Claim | Declaration | Status |
|---|---|---|
| Total weight, weight at/left/right of a position, weighted median, support, beats | `total`, `weightLE`, `weightLT`, `weightGT`, `IsWeightedMedian`, `support`, `Beats` | DEFINITION |
| Weight splits: `weightLE + weightGT = total`, and the mirror split | `weightLE_add_weightGT`, `weightGE_add_weightLT` | PROVED |
| **The weighted median is unbeaten** (nonnegative weights): no position beats it in a pairwise challenge | `median_unbeaten` | PROVED-WEAKER than Black (1948): symmetric distance preferences on a line only, not every single-peaked profile; a weak Condorcet winner (ties possible) |
| A weighted median exists at some actor's position (at least one actor) | `exists_weightedMedian` | PROVED |
| **Focal outcome**: with weights `c·s`, some actor's position is a weighted median and unbeaten | `forecast_focal` | PROVED-WEAKER: models only the starting point of Bueno de Mesquita's forecasting model; the expected-utility challenge rounds, risk attitudes and perceptions are missing |

No median voter theorem exists elsewhere in this library at the time of writing, so there is no
link to make; `median_unbeaten` is the first.

---

## Where this runs counter to the program's ontology

What the source gets right: leaders are kept in office by a few people and the price of that
loyalty depends on how many must be satisfied against how many might replace them. The
`W/S` ratio, the private-goods versus public-goods split, and the survival results follow
cleanly from that, and the Lean statements reproduce them under stated premises. Treating
leaders and challengers as persons, with "the state" as no agent, is the right level.

Where it runs counter. (i) `W` and `S` are two counts. Who is in the coalition, how the
members are tied to each other and to the leader, and how those ties change are collapsed
into a ratio; `slack_not_ratio_function` already shows that the ratio does not determine
slack. A coalition is a high-dimensional network of persons, and the counts are a
low-dimensional proxy for it. (ii) Loyalty is a one-shot comparison between one incumbent
offer and one challenger promise; the book's dynamic game is not formalised, and the
`W/S` inclusion chance enters only as a named premise. Real tenure unfolds as continuing
interaction, not discrete rounds. (iii) The challenger's promise is fixed by a budget `R` and
a revenue shock; natural variation in revenue and in members' circumstances is reduced to one
number. (iv) Members' preferences are taken as given and fixed, with payoffs summed over
goods; shifts in what members expect of each other are outside the model. (v) The
forecasting section assumes distance preferences on a single policy line, a low-dimensional
reading of positions that in practice have many dimensions; only the starting point of the
forecasting model is formalised.

None of this makes the theorems false; it limits what they show about real polities.
