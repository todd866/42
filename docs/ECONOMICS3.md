# Economics, part 3: codes and coordination

Continues `docs/ECONOMICS.md` and `docs/ECONOMICS2.md`. Library: `lean/FortyTwo/Economics/`
(aggregator `lean/FortyTwo/Economics.lean`; every module is listed in `lean/FortyTwoAudit.lean`).
No `sorry`, `axiom` or `native_decide`; `#print axioms` on each headline theorem shows only
`propext`, `Classical.choice` and `Quot.sound`.

The theme is conventions that let individuals coordinate beyond what payoffs alone deliver: an
agreed medium of exchange, confidence in a deposit contract, a bargain over rights, a vote.
Labels: **BRIDGE** = a classical published result, stated faithfully and re-proved here;
**PROVED** = a statement new as stated here (a corollary, a counterpart, a caveat, or a helper);
DEFINITION; PROVED-WEAKER; NAMED PREMISE; ILLUSTRATION. `[verify]` marks bibliographic details not
checked against the source. Individuals act throughout: traders, depositors, neighbours, voters.
A bank is the depositors' joint arrangement, not an agent.

## 1. The Coase theorem, finite bargaining version (`FortyTwo.Economics.Coase`)

Setting. Two individuals, a finite set of actions, money payoffs `v₁`, `v₂` (transferable
utility). The assignment of rights fixes the default action `d` (what the rights holder can insist
on). Outcomes: no deal (default stands) or a deal on action `a` with a transfer `t`; a deal costs
`k ≥ 0`, split equally. `S = W(a*) - W(d)` is the surplus from moving to an efficient action `a*`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Problem`, `Outcome`, `welfare`, `Efficient`, `action`, `pay₁`, `pay₂`, `IR`, `Dominates`, `ParetoEfficient`, `split` | Payoffs; outcomes; joint welfare; efficient action; payoffs with cost `k`; individual rationality; Pareto dominance and efficiency; the surplus-splitting deal. | DEFINITION | |
| `joint_noDeal` | Joint payoff with no deal is `W(d)` (the definitions unfolded, `rfl`). | DEFINITION | |
| `joint_deal`, `not_pareto_of_joint_lt`, `split_pareto_IR` | Joint payoff of a deal is `W(a) - k`; with transferable utility, any outcome with joint payoff below a deal's is Pareto-dominated; the splitting deal is Pareto efficient and individually rational when `S ≥ k`. | PROVED (helper) | |
| `split_payoffs` | The splitting deal pays each individual her default payoff plus half the net surplus: the rights assignment fixes the distribution. | PROVED | |
| `coase_theorem` | With zero transaction costs, for every default (every assignment of rights), a Pareto-efficient, individually rational outcome exists and every Pareto-efficient outcome takes a welfare-maximising action. | BRIDGE | Coase (1960); Stigler (1966) [verify] |
| `efficient_of_surplus_gt_cost` | With cost `k < S`, every Pareto-efficient outcome takes a welfare-maximising action. | PROVED | |
| `inefficiency_persists` | With `0 < S < k`, every individually rational outcome is "no deal", the default is inefficient, and "no deal" is Pareto efficient. | PROVED | |

Limits. At `S = k` both a deal and no deal are Pareto efficient; that knife edge is left out of
the statements. Bargaining is modelled by efficiency and individual rationality, not by a
particular protocol; `split` is one Pareto-efficient deal (the Nash bargaining split with
transferable utility).

Sources: R. H. Coase (1960), "The problem of social cost", *Journal of Law and Economics* 3, 1–44;
G. J. Stigler (1966), *The Theory of Price*, 3rd ed. [verify: page of the "Coase theorem"
formulation]. Prior art (searched 9 Dec 2026, Mathlib and web): none found in Lean.

## 2. Bank runs as coordination failure (`FortyTwo.Economics.BankRuns`)

Setting. Diamond and Dybvig (1983): a measure-one continuum of depositors, each depositing one
unit; return `R > 1` at date 2 or `1` if liquidated at date 1; a fraction `λ ∈ (0,1)` is
impatient; the contract promises `r₁` at date 1 under sequential service. With a fraction `f`
withdrawing at date 1: withdrawers get `r₁` if `f r₁ ≤ 1`, else `1/f` in expectation; those who
wait get `R(1 - f r₁)/(1 - f)` if `f r₁ ≤ 1`, else nothing.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Bank`, `early`, `late`, `NoRunEq`, `RunEq`, `lateStar`, `earlySusp`, `earlyIns`, `lateIns` | Parameters; payoffs to withdrawing and waiting; no-run equilibrium (patient depositors weakly prefer to wait); self-fulfilling run (for all `f` close enough to 1, waiting is weakly worse); the no-run date-2 payment; payoffs under suspension and under insurance. | DEFINITION | Diamond and Dybvig (1983) |
| `noRun_iff` | With `λ r₁ ≤ 1`, no-run is an equilibrium iff `r₁ ≤ R(1 - λ r₁)/(1 - λ)` (the definitions unfolded). | DEFINITION | |
| `noRun_iff'` | With `λ r₁ ≤ 1`, no-run is an equilibrium iff `r₁ ≤ R / (1 + λ(R - 1))`. | BRIDGE | Diamond and Dybvig (1983) |
| `run_iff` | A run is self-fulfilling iff `r₁ > 1`. | BRIDGE | same |
| `run_equilibrium` | If `r₁ > 1`, a run is self-fulfilling (one direction of `run_iff`). | PROVED (helper) | |
| `two_equilibria` | If `1 < r₁ ≤ R/(1 + λ(R - 1))`, both no-run and run are equilibria. | BRIDGE | same |
| `no_run_pressure` | If `r₁ ≤ 1`, at every partial run `0 ≤ f < 1` waiting is strictly better than withdrawing. | PROVED | |
| `suspension_eliminates_run` | With suspension at `λ` and `r₁ < R(1 - λ r₁)/(1 - λ)`, for every fraction `f ≥ λ` of withdrawal requests, asking to withdraw pays a patient depositor strictly less than the no-run date-2 payment (`earlySusp f < lateStar`). | PROVED | cf. Diamond and Dybvig (1983) |
| `insurance_eliminates_run` | Under insurance modelled as guaranteed payoffs, with the same strict inequality, waiting is strictly better whatever others do. The conclusion is the hypothesis read through the definitions. | ILLUSTRATION | modelled on Diamond and Dybvig (1983) |

Exact conditions, together: a run is self-fulfilling exactly when `r₁ > 1` (`run_iff`: the
contract provides liquidity insurance beyond the liquidation value), and the no-run equilibrium
exists exactly when `r₁ ≤ R/(1 + λ(R - 1))` (`noRun_iff'`).

Limits. At `f = 1` with `r₁ ≤ 1` the late payoff `R(1 - r₁)/0` is undefined in the continuum, so
the run equilibrium is defined through near-total withdrawal (`RunEq`). Optimality of the
contract is not formalised. Deposit insurance is modelled by its guaranteed payoffs, not by the
tax that finances it, so its elimination of runs is not proved here (`insurance_eliminates_run`
is an ILLUSTRATION). For suspension of convertibility only the payoff inequality
`earlySusp f < lateStar` for `f ≥ λ` is proved; no equilibrium of the suspension game is
formalised, so the claim that suspension removes the run equilibrium is not proved here either.

Source: D. W. Diamond and P. H. Dybvig (1983), "Bank runs, deposit insurance, and liquidity",
*Journal of Political Economy* 91(3), 401–419. Prior art (searched 9 Dec 2026, Mathlib and web):
none found in Lean.

## 3. The Condorcet jury theorem and the correlated-voter caveat (`FortyTwo.Economics.Condorcet`)

Setting. `n` voters, a question with a right answer. An outcome is the set `t` of voters who are
right; a joint distribution `μ` assigns probabilities to outcomes. The majority is right when
`n < 2|t|`; majority accuracy is `∑_t [n < 2|t|] μ t`. Independent voters: `μ t = ∏_i (p if i ∈ t
else 1 - p)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `accuracy`, `iidProb`, `tail`, `majAcc`, `perfectlyCorrelated` | Majority accuracy of a joint distribution; the independent distribution (a product); binomial upper tail; accuracy with `2m + 1` independent voters; the perfectly correlated distribution. | DEFINITION | |
| `iidProb_eq`, `accuracy_iid` | The product probability is `p^|t|(1-p)^(n-|t|)`; with `2m + 1` independent voters the majority accuracy equals the binomial tail `∑_{k ≥ m+1} C(n,k)p^k(1-p)^(n-k)`. | PROVED (helper) | |
| `tail_succ`, `tail_sub_tail`, `tail_zero`, `term_mono`, `one_sub_majAcc_le`, `perfectlyCorrelated_spec` | Conditioning on the last voter; consecutive tails differ by one binomial term; the full sum is 1; terms increase up to the middle; `1 - accuracy ≤ 2(4p(1-p))^m`; the correlated distribution is a probability distribution with each voter right with probability `p`. | PROVED (helper) | |
| `majAcc_succ_sub` | Adding two voters changes accuracy by exactly `C(2m+1,m)(p(1-p))^(m+1)(2p - 1)`. | PROVED | the identity is classical [verify: e.g. Grofman, Owen and Feld 1983] |
| `condorcet_strictMono` | With independent voters and `1/2 < p < 1`, majority accuracy strictly increases in the odd number of voters. | BRIDGE | Condorcet (1785); Grofman, Owen and Feld (1983) [verify] |
| `condorcet_tendsto_one` | With independent voters and `1/2 < p ≤ 1`, majority accuracy tends to 1 as the odd number of voters `2m + 1` tends to infinity. | BRIDGE | Condorcet (1785) |
| `correlated_accuracy` | If the joint distribution puts all weight on "all right" and "all wrong" and each voter is right with probability `p`, majority accuracy is exactly `p` for every `n ≥ 1`. | PROVED | the caveat discussed by Ladha (1992) |

What the caveat makes exact. Both theorems hold the individual competence `p` fixed; only the
dependence between voters changes. Under independence accuracy rises to 1; under perfect
correlation it stays at `p`. The jury theorem is a statement about independence, not about
numbers.

Sources: Marquis de Condorcet (1785), *Essai sur l'application de l'analyse à la probabilité des
décisions rendues à la pluralité des voix*; B. Grofman, G. Owen and S. L. Feld (1983), "Thirteen
theorems in search of the truth", *Theory and Decision* 15(3), 261–278 [verify]; K. K. Ladha
(1992), "The Condorcet jury theorem, free speech, and correlated votes", *American Journal of
Political Science* 36(3), 617–634 [verify]. Prior art (searched 9 Dec 2026, Mathlib and web): see
the note at the end of this document.

## 4. Money as a convention: Kiyotaki and Wright, model A (`FortyTwo.Economics.KiyotakiWright`)

Setting. Three types of trader in equal numbers and three goods. Type `i` consumes good `i` and on
consuming produces good `i + 1` (mod 3); each always holds one unit of a good other than her own.
Storing good `j` costs `c j` per period with `c 0 < c 1 < c 2` (common to all types); consuming
yields `u > 0`. Traders meet in random pairs and swap when both accept. (The paper's goods 1, 2, 3
and types I, II, III are indices 0, 1, 2 here.)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Profile`, `fund`, `spec`, `after`, `next`, `Admissible`, `Stationary`, `mkt`, `Equilibrium`, `mk` | Strategy profiles; the fundamental and speculative profiles; the result of a meeting; one period of random matching; distributions of holdings; steady states; marketability (chance of meeting a holder of one's consumption good who accepts what one holds); steady-state equilibrium; coordinates. | DEFINITION | Kiyotaki and Wright (1989) |
| `BestResponse` | A trader accepts a good she does not consume iff its extra storage cost is below its marketability gain times `u`. | NAMED PREMISE | Kiyotaki and Wright (1989), the undiscounted decision rule [verify] |
| `eq_mk`, `mk_admissible`, `stationary_fund_mk`, `stationary_spec_mk`, `bestResponse_iff` | Coordinates for distributions; the steady-state equations of each profile, computed from the matching dynamics; reduction of best responses to six choices. | PROVED (helper) | |
| `stationary_fund_iff` | Under fundamental strategies the steady state is unique: all of type 0 hold good 1, half of type 1 hold good 2, all of type 2 hold good 0. | PROVED | matches Kiyotaki and Wright (1989) [verify] |
| `stationary_spec_iff` | Under speculative strategies the steady state is unique, with shares `√2/2`, `√2 - 1` and `1`. | PROVED | matches Kiyotaki and Wright (1989) [verify] |
| `fundamental_iff` | Given the decision rule, the fundamental profile is an equilibrium iff `c 2 - c 1 > u/6`. | CONDITIONAL (on `BestResponse`) | Kiyotaki and Wright (1989), model A [verify: threshold, and whether their condition carries a discount factor] |
| `speculative_iff` | Given the decision rule, the speculative profile is an equilibrium iff `c 2 - c 1 < (√2 - 1) u/3`. | CONDITIONAL (on `BestResponse`) | same [verify] |
| `medium_of_exchange_iff` | Given the decision rule, among the two profiles, an equilibrium in which type-0 traders accept good 2 (which they do not consume and which is costliest to store) for good 1 exists iff `c 2 - c 1 < (√2 - 1) u/3`. | CONDITIONAL (on `BestResponse`) | corollary of `speculative_iff` |

What is proved and what is assumed. The steady states are derived from the random-matching
dynamics (both existence and uniqueness), and every best-response condition is checked for all
six choices of all three types. What is assumed is the decision rule itself (`BestResponse`):
the paper obtains it from each trader's Bellman equation; that derivation is not formalised. Not
covered: type-specific storage costs, discounting, model B, mixed-strategy equilibria (for
`(√2 - 1)u/3 ≤ c 2 - c 1 ≤ u/6` neither pure profile is an equilibrium; at `c 2 - c 1 = u/6` the
fundamental profile fails because the rule requires a strict gain to accept), and fiat money.

Source: N. Kiyotaki and R. Wright (1989), "On money as a medium of exchange", *Journal of
Political Economy* 97(4), 927–954. Prior art: see below.

## Prior art (searched 9 Dec 2026)

Local Mathlib (including `Archive/` and `Counterexamples/`), grepped for `Condorcet`, `jury theorem`,
`Coase`, `Dybvig`, `Kiyotaki` and `bank run`, contains none of these results. Web
searches found no Lean formalisation of the Coase theorem, Diamond–Dybvig, Kiyotaki–Wright or the
Condorcet jury theorem (one query per topic; not exhaustive). Related: D. Lü, "The Coase theorem
and ideal exchanges" (arXiv 2504.11484) gives a set-theoretic formal proof of a Coase theorem under
"ideal exchanges" and shows some common versions fail under the simplest bargaining protocol,
which is why the version here is stated through Pareto efficiency and individual rationality
rather than a protocol [verify]. The Lean 4 libraries EconCSLib (two independent projects, arXiv
2606.13306 and 2606.16144) cover auctions, matching and mechanism design, not these topics
[verify]. All proofs here are independent.

## Label counts (this document)

Headline results: BRIDGE 6 (`coase_theorem`, `noRun_iff'`, `run_iff`, `two_equilibria`,
`condorcet_strictMono`, `condorcet_tendsto_one`); PROVED 9
(`split_payoffs`, `efficient_of_surplus_gt_cost`, `inefficiency_persists`, `no_run_pressure`,
`suspension_eliminates_run`, `majAcc_succ_sub`, `correlated_accuracy`, `stationary_fund_iff`,
`stationary_spec_iff`);
CONDITIONAL 3 (`fundamental_iff`, `speculative_iff`, `medium_of_exchange_iff`, all on the NAMED
PREMISE `BestResponse`); ILLUSTRATION 1 (`insurance_eliminates_run`). Helpers and definitions as
labelled in the tables.

Not done: the Kiyotaki–Wright decision rule from the Bellman equations, type-specific costs,
model B and mixed equilibria; Diamond–Dybvig contract optimality and the tax financing of
insurance; the Coase knife edge `S = k`; the jury theorem for even `n` or heterogeneous competence.
