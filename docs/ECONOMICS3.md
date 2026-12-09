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
| `joint_noDeal`, `joint_deal`, `not_pareto_of_joint_lt`, `split_pareto_IR` | Joint payoffs; with transferable utility, any outcome with joint payoff below a deal's is Pareto-dominated; the splitting deal is Pareto efficient and individually rational when `S ≥ k`. | PROVED (helper) | |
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
| `Bank`, `early`, `late`, `NoRunEq`, `RunEq`, `lateStar`, `earlySusp`, `earlyIns`, `lateIns` | Parameters; payoffs to withdrawing and waiting; the two equilibrium conditions; the no-run date-2 payment; payoffs under suspension and under insurance. | DEFINITION | Diamond and Dybvig (1983) |
| `noRun_iff` | With `λ r₁ ≤ 1`, no-run is an equilibrium iff `r₁ ≤ R(1 - λ r₁)/(1 - λ)`. | BRIDGE | Diamond and Dybvig (1983) |
| `noRun_iff'` | Equivalently `r₁ ≤ R / (1 + λ(R - 1))`. | PROVED | |
| `run_equilibrium` | If `r₁ > 1`, everyone withdrawing is an equilibrium. | BRIDGE | same |
| `two_equilibria` | If `1 < r₁ ≤ R/(1 + λ(R - 1))`, both no-run and run are equilibria. | BRIDGE | same |
| `no_run_pressure` | If `r₁ ≤ 1`, at every partial run `0 ≤ f < 1` waiting is strictly better than withdrawing. | PROVED | |
| `suspension_eliminates_run` | With suspension at `λ` and `r₁ < R(1 - λ r₁)/(1 - λ)`, waiting is strictly better whatever fraction asks to withdraw. | BRIDGE | same |
| `insurance_eliminates_run` | Under insurance (guaranteed payoffs), with the same strict inequality, waiting is strictly better whatever others do; the run is not an equilibrium. | PROVED | modelled on Diamond and Dybvig (1983) |

Exact conditions, together: runs are possible exactly when `r₁ > 1` (the contract provides
liquidity insurance beyond the liquidation value; `run_equilibrium` and `no_run_pressure`), and
the good equilibrium coexists exactly when `r₁ ≤ R/(1 + λ(R - 1))`.

Limits. At `f = 1` with `r₁ ≤ 1` the late payoff `R(1 - r₁)/0` is undefined in the continuum, so
that case is stated through partial runs. Optimality of the contract is not formalised.
Insurance is modelled by its guaranteed payoffs, not by the tax that finances it, so
`insurance_eliminates_run` is close to its definition and is labelled PROVED, not BRIDGE.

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
| `majAcc_succ_sub` | Adding two voters raises accuracy by exactly `C(2m+1,m)(p(1-p))^(m+1)(2p - 1)`. | PROVED | the identity is classical [verify: e.g. Grofman, Owen and Feld 1983] |
| `condorcet_strictMono` | With independent voters and `1/2 < p < 1`, majority accuracy strictly increases in the odd number of voters. | BRIDGE | Condorcet (1785); Grofman, Owen and Feld (1983) [verify] |
| `condorcet_tendsto_one` | With independent voters and `1/2 < p ≤ 1`, majority accuracy tends to 1. | BRIDGE | Condorcet (1785) |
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
