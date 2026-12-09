# Economics: classical results in Lean 4

Library: `lean/FortyTwo/Economics/` (aggregator `lean/FortyTwo/Economics.lean`). Every module
imports Mathlib only. Each result below is a classical theorem stated faithfully in a finite
setting and proved without `sorry`, `axiom` or `native_decide`; `#print axioms` on each headline
theorem shows only `propext`, `Classical.choice` and `Quot.sound`.

Labels: BRIDGE (a classical result, stated faithfully and re-proved in Lean in the setting
given), PROVED (a new statement, or a construction or lemma of this library; the Lean statement
is the sentence in the table), PROVED-WEAKER (what is missing is said), CONDITIONAL (premises
listed), DEFINITION, ILLUSTRATION, NAMED PREMISE, THESIS. No result here is used as given without
proof. The source cited beside a BRIDGE or PROVED row says where the result comes from, not that
the source's own proof is reproduced. Bibliographic details are given from the literature as commonly cited; `[verify]` marks
details (theorem numbers, attributions, page ranges of books) not checked against the source.

Individuals act throughout: bidders, reporters, proposers, voters, buyers and sellers are
individual people.

Summary (9 Dec 2026): 7 modules; 16 classical theorems BRIDGE and 16 headline declarations PROVED
(non-vacuity, constructions, proof steps and the finite lemons results), plus PROVED helper lemmas
listed in the tables; the rest DEFINITION; no CONDITIONAL, NAMED PREMISE, ILLUSTRATION or THESIS
entries. Matching is the classical marriage setting: equal-size sides, complete strict lists.
Every target in the brief was proved: deferred acceptance (termination, stability,
proposer-optimality, receiver-pessimality, proposer strategy-proofness), second-price and
VCG truthfulness, Arrow's theorem, May's theorem, lemons unravelling (as an iff), and the first
welfare theorem. Not attempted: Gibbard–Satterthwaite; the group version of Dubins–Freedman;
Groves's converse (Green–Laffont, Holmström); the second welfare theorem.

No high-dimensional reading is attached to these results: they are classical theorems in finite
settings, kept as bridges the rest of the library can cite.

## 1. Auctions (`FortyTwo.Economics.Auctions`)

Setting. Finitely many bidders (`ι`, `Fintype`). Second-price: real bids; the winner is chosen by
any rule under which exactly one bidder wins and the winner has a highest bid (`IsHighestBidRule`;
ties may be broken in any way, and the theorems hold for every such rule). The winner pays the
highest other bid (`0` if she bids alone); utility is quasi-linear (value minus price, or `0`).
Groves/VCG: finite nonempty outcome set `A`; each individual reports a valuation `A → ℝ`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `highestOther` | The highest bid among the other bidders (`0` if none). | DEFINITION | |
| `IsHighestBidRule` | A tie-breaking rule: exactly one winner, and the winner has a highest bid. | DEFINITION | |
| `spUtility` | Second-price utility: value minus highest other bid if winning, else `0`. | DEFINITION | |
| `exists_highestBidRule` | With at least one bidder an admissible tie-breaking rule exists (the hypotheses below are not vacuous). | PROVED | |
| `secondPrice_truthful_dominant` | For every admissible tie-break, every bidder, every profile of the others' bids and every alternative bid, bidding one's value gives at least the utility of the alternative. | BRIDGE | Vickrey (1961) |
| `secondPrice_truthful_strictly_better_somewhere` | With at least two bidders, for every bid other than one's value there is a profile of the others' bids against which truthful bidding is strictly better (under every admissible tie-break). With the line above: truthful bidding is weakly dominant in the strict textbook sense. | BRIDGE | Vickrey (1961) |
| `welfare`, `welfareOthers`, `IsEfficient` | Reported welfare; welfare of the others; an efficient rule picks a reported-welfare maximiser. | DEFINITION | |
| `exists_efficient_rule` | An efficient choice rule exists for every finite nonempty outcome set. | PROVED | |
| `others`, `grovesPayment`, `grovesUtility` | Groves payment of `i` = an arbitrary term of the *others'* reports (its argument type excludes `i`'s report) minus the others' reported welfare at the chosen outcome; quasi-linear utility. | DEFINITION | Groves (1973) |
| `groves_truthful_dominant` | For every efficient rule and every Groves payment scheme, truthful reporting is a dominant strategy: for every report profile of the others and every misreport, the true valuation gives at least as much utility. | BRIDGE | Groves (1973) |
| `clarkePivot`, `vcgPayment` | Clarke pivot term: the others' best achievable reported welfare; the VCG payment. | DEFINITION | Clarke (1971) |
| `vcg_truthful_dominant` | VCG (efficient rule, Clarke-pivot payments) is dominant-strategy truthful. | BRIDGE | Vickrey (1961), Clarke (1971), Groves (1973) |
| `vcg_payment_nonneg` | Under the Clarke pivot every payment is non-negative. | BRIDGE | Clarke (1971) |

What is not covered: Groves's converse (Green and Laffont 1977, Holmström 1979: on rich domains
only Groves mechanisms are efficient and truthful); budget balance (VCG is in general not budget
balanced); individual rationality of VCG (needs non-negative valuations and a "no-one" outcome).

Sources:
* W. Vickrey (1961), "Counterspeculation, auctions, and competitive sealed tenders", *Journal of
  Finance* 16(1), 8–37.
* E. H. Clarke (1971), "Multipart pricing of public goods", *Public Choice* 11, 17–33.
* T. Groves (1973), "Incentives in teams", *Econometrica* 41(4), 617–631.

Prior art: Vickrey's theorem and VCG have been formalised in Isabelle/HOL (Archive of Formal Proofs
entry `Vickrey_Clarke_Groves`, Caminati, Kerber, Lange and Rowat; the auction-theory toolbox of
Lange, Rowat and Kerber), and Vickrey's theorem also in Theorema, Mizar and Hets/CASL/TPTP
(comparison study by Kerber, Lange and Rowat, 2013 [verify]); a Coq framework covers VCG
incentive properties [verify]. A web search on 9 Dec 2026 for Lean formalisations of Vickrey or
VCG auctions found none. This module is an independent re-proof.

## 2. Matching (`FortyTwo.Economics.Matching`)

Setting. The marriage problem of Gale and Shapley: two finite sides of equal size, proposers `M`
and receivers `W`; each individual has a complete strict ranking of the other side
(`Market.rankM`, `Market.rankW`, rank `0` most preferred). A matching is a bijection `M ≃ W`.
The algorithm is an actual iterated function on a state `k : M → ℕ` (how many receivers have
rejected each proposer): every proposer proposes to his best receiver not yet rejecting him,
every receiver keeps her best proposal and rejects the rest (simultaneous rounds).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Market` | Equal-size finite sides, complete strict rankings. | DEFINITION | |
| `Market.Blocks`, `Market.Stable` | A pair blocks a matching if each strictly prefers the other to their assigned partner; stable = no blocking pair. | DEFINITION | Gale and Shapley (1962) |
| `Market.propose`, `Market.Kept`, `Market.step`, `Market.reach`, `Market.daState` | One round of deferred acceptance; the state after `t` rounds; the output state after `|W|²` rounds. | DEFINITION | Gale and Shapley (1962) |
| `Market.Bounded`, `Market.RejInv`, `Market.OptInv` | Invariants: nobody exhausts his list; every receiver who rejected `m` now holds someone she ranks above `m`; nobody who rejected `m` is his partner in any stable matching. | DEFINITION | |
| `Market.reach_inv` | Every reached state satisfies the three invariants. | PROVED | |
| `Market.da_terminates` | After `|W|²` rounds the algorithm is at a fixed point (no further rejections). | BRIDGE | Gale and Shapley (1962) |
| `Market.daPropose_bijective` | At the fixed point the proposals form a bijection from proposers to receivers. | PROVED | |
| `Market.daMatching` | The deferred-acceptance matching (that bijection). | DEFINITION | |
| `Market.daMatching_stable` | The deferred-acceptance matching is stable. | BRIDGE | Gale and Shapley (1962), Theorem 1 [verify: numbering] |
| `Market.exists_stable_matching` | Every such market has a stable matching. | BRIDGE | Gale and Shapley (1962), Theorem 1 [verify: numbering] |
| `Market.daMatching_proposer_optimal` | For every stable matching `ν` and every proposer `m`, `m` ranks his deferred-acceptance partner at least as high as `ν m`. | BRIDGE | Gale and Shapley (1962), Theorem 2 [verify: numbering] |
| `Market.daMatching_receiver_pessimal` | For every stable matching `ν` and every receiver `w`, `w` ranks `ν`'s partner at least as high as her deferred-acceptance partner. | BRIDGE | McVitie and Wilson (1971) [verify attribution] |

Not covered: unequal sides, unacceptable partners and the college-admissions (many-to-one)
version. Strategy-proofness for proposers is in section 6.

Sources:
* D. Gale and L. S. Shapley (1962), "College admissions and the stability of marriage", *American
  Mathematical Monthly* 69(1), 9–15.
* D. G. McVitie and L. B. Wilson (1971), "The stable marriage problem", *Communications of the ACM*
  14(7), 486–490 [verify].

Prior art (from a web search on 9 Dec 2026; the repositories were not opened): Nipkow, verified
Gale–Shapley in Isabelle/HOL (*J. Automated Reasoning*, 2024); Isabelle AFP `Stable_Matching`
(Gammie); a Lean 4 package `hwatheod/galeShapley` on the Lean reservoir, described as proving
stability and proposer optimality [verify]; a Lean 4 development of aggregate deferred acceptance
accompanying arXiv 2304.12171 [verify]. This module is an independent re-proof.

## 3. Market for lemons (`FortyTwo.Economics.Lemons`)

Setting. `n + 1` quality types `q 0 < … < q n`, positive population weights `wt i`; each seller
is an individual who knows her quality and sells at price `p` iff `q i ≤ p`; buyers value quality
`x` at `β * x` (`β > 0`) and pay `β` times the mean quality on offer. An equilibrium price `p`:
something is offered and `p = β * mean (pool p)`. The unravelling condition: for each type `j`
above the lowest, `β * mean (types ≤ j) < q j`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Market`, `Market.pool`, `Market.mean`, `Market.IsEquilibrium`, `Market.Unravels` | The market, the offered pool, weighted mean quality, equilibrium price, unravelling condition. | DEFINITION | Akerlof (1970), discrete version |
| `Market.mean_mono` | Adding types of higher quality than all those present does not lower the mean. | PROVED | |
| `Market.equilibrium_only_lowest` | Under the unravelling condition, at every equilibrium price only the lowest type is offered and the price is `β * q 0`. | PROVED | Akerlof (1970), discrete version |
| `Market.equilibrium_lowest_exists` | If the lowest type sells at `β * q 0` (`q 0 ≤ β * q 0`), under the unravelling condition `β * q 0` is an equilibrium price. | PROVED | |
| `Market.exists_equilibrium_above_lowest_of_not_unravels` | If the unravelling condition fails, some equilibrium price has a type above the lowest on offer. | PROVED | |
| `Market.unravels_iff` | The unravelling condition holds iff every equilibrium trades only the lowest type. | PROVED | |
| `Market.mean_lt` | The mean lies strictly below an upper bound that some member falls short of. | PROVED (helper) | |
| `Market.unravels_of_beta_eq_one` | When buyers pay exactly the expected quality on offer (`β = 1`), the unravelling condition holds. | PROVED | |
| `Market.face_value_unravelling` | With `β = 1` and no further hypothesis: `q 0` is an equilibrium price, and every equilibrium trades only the lowest type at price `q 0`. | PROVED | Akerlof (1970), discrete version |

How this differs from Akerlof (1970): his example has a continuum of qualities uniform on `[0, 2]`,
sellers valuing quality at `x` and buyers at `3x/2`, and no trade at any positive price [verify:
details of the example]. With
finitely many types the lowest type always trades, so "collapse" here means "only the lowest type
trades". The necessary-and-sufficient form (`unravels_iff`) is proved here; it is not claimed to be
in Akerlof's paper.

Source: G. A. Akerlof (1970), "The market for 'lemons': quality uncertainty and the market mechanism",
*Quarterly Journal of Economics* 84(3), 488–500. Prior art: a web search on 9 Dec 2026 for Lean,
Isabelle or Coq formalisations of the lemons model found none.

## 4. First welfare theorem (`FortyTwo.Economics.Welfare`)

Setting. Finitely many individuals `ι` and goods `G`; individual `i` has a consumption set
`X i ⊆ ℝ^G`, a utility function `u i` and an endowment `e i`; prices `p : G → ℝ` (no sign
restriction). Preferences are utility-represented (the textbook statement uses rational preference
relations; this is their utility-representable case).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Economy`, `value`, `Economy.Feasible`, `Economy.LocallyNonsatiated`, `Economy.IsCompetitiveEquilibrium`, `Economy.ParetoEfficient` | Exchange economy; value of a bundle; feasibility (total consumption = total endowment); local non-satiation (coordinatewise-close strictly better bundle in `X i`); competitive equilibrium (feasible, affordable, utility-maximising on the budget set); Pareto efficiency. | DEFINITION | Mas-Colell, Whinston and Green (1995), Ch. 16 [verify] |
| `Economy.cost_ge_of_weakly_preferred` | Under local non-satiation, a bundle weakly preferred to the equilibrium bundle costs at least the individual's wealth (proved from local non-satiation). | PROVED | |
| `Economy.cost_gt_of_strictly_preferred` | A strictly preferred bundle costs strictly more than wealth. | PROVED | |
| `Economy.first_welfare_theorem` | If every individual's utility is locally non-satiated, every competitive-equilibrium allocation is Pareto efficient. | BRIDGE | Arrow (1951), Debreu (1959) [verify]; MWG Prop. 16.C.1 [verify] |

Sources: K. J. Arrow (1951), "An extension of the basic theorems of classical welfare economics",
*Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability*, 507–532
[verify]; G. Debreu (1959), *Theory of Value*, Cowles Foundation Monograph 17 [verify]; A.
Mas-Colell, M. D. Whinston and J. R. Green (1995), *Microeconomic Theory*, Oxford University Press.
Prior art: Isabelle/HOL, Archive of Formal Proofs `First_Welfare_Theorem` (Parsert and Kaliszyk;
"Formal microeconomic foundations and the First Welfare Theorem", CPP 2018), covering a pure exchange
economy and an Arrow–Debreu model. A web search on 9 Dec 2026 found no Lean formalisation.

## 5. Social choice: Arrow's impossibility theorem (`FortyTwo.Economics.Arrow`)

Setting. Finitely many voters `ι` (individuals) and finitely many alternatives `α`, at least three.
Each voter has a strict linear order (`Linear`); a social welfare function maps every profile of
strict linear orders to a social weak order (`Weak`: complete, transitive, ties allowed). So `arrow`
is the theorem for strict individual orders and weak social orders. Allowing social ties makes it
cover the strict-output version. It does not prove the version on weak individual orders: a rule
on weak profiles restricted to strict profiles keeps weak Pareto and IIA, but a dictator of the
restriction need not dictate on weak profiles.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Linear`, `Weak`, `Weak.P` | Strict linear order; weak order; strict part of a weak order. | DEFINITION | |
| `WeakPareto`, `IIA`, `IsDictator` | Unanimous strict preference is socially strict; the social ranking of `a` against `b` depends only on the voters' rankings of `a` against `b`; `d`'s strict preferences are always socially strict. | DEFINITION | Arrow (1950, 1951) |
| `lex`, `score3`, `score2bot`, `liftProfile`, `sweep`, `step3Profile` | Construction of strict orders and profiles used in the proof. | DEFINITION | |
| `extremal` | If every voter puts `b` first or last, society puts `b` strictly first or strictly last. | PROVED | Geanakoplos (2005), step 1 |
| `exists_pivot` | For every alternative `b` there is a voter who dictates over all pairs not involving `b` and who is pivotal for `b` (two profiles differing only in that voter's order, `b` socially last in one, socially first in the other). | PROVED | Geanakoplos (2005), steps 2–3 |
| `arrow` | With at least three alternatives, every social welfare function satisfying weak Pareto and IIA has a dictator. | BRIDGE | Arrow (1950, 1951) |
| `arrow_impossibility` | With at least three alternatives, no social welfare function satisfies weak Pareto, IIA and non-dictatorship. | BRIDGE | Arrow (1950, 1951) |
| `Linear.toWeak` | A strict order viewed as a weak order. | DEFINITION | |
| `Linear.toWeak_P` | The strict part of that weak order is the original strict order. | PROVED (helper) | |
| `dictatorship_satisfies` | Every dictatorship satisfies weak Pareto and IIA (the hypotheses of `arrow` are consistent). | PROVED | |

Sources: K. J. Arrow (1950), "A difficulty in the concept of social welfare", *Journal of Political
Economy* 58(4), 328–346; K. J. Arrow (1951), *Social Choice and Individual Values*, Wiley; J.
Geanakoplos (2005), "Three brief proofs of Arrow's impossibility theorem", *Economic Theory* 26(1),
211–215.

Prior art (BRIDGE note): Arrow's theorem was formalised in Lean 3 by Davidson and Souther (2021),
`asouther4/lean-social-choice`, listed in Mathlib's `docs/1000.yaml`; in Isabelle/HOL by Nipkow ("Social
choice theory in HOL", *J. Automated Reasoning*, 2009; Archive of Formal Proofs), following
Geanakoplos; and in Mizar by Wiedijk. A web search on 9 Dec 2026 also reports standalone Lean 4
proofs not in Mathlib (one following Sen's book mentioned on the Lean Zulip, and one following Yu's
2012 one-shot proof) [verify: not opened]. None is a dependency of this repository, so this module is
an independent Lean 4 re-proof and the theorem is re-proved here (BRIDGE) rather than imported.

## 6. Incentives in deferred acceptance (`FortyTwo.Economics.MatchingIncentives`)

Same markets and algorithm as section 2.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Market.reach_mono`, `Market.reach_eq_daState`, `Market.reach_le_daState`, `Market.held_mono` | Rejection counts never fall; from round `|W|²` on the state is the output state; a receiver who receives a proposal keeps receiving one from someone she ranks at least as high. | PROVED (helpers) | |
| `Market.Improves` | Proposer `m` strictly prefers his partner in `μ` to his deferred-acceptance partner. | DEFINITION | |
| `Market.blocking_lemma` | If some proposer strictly prefers a perfect matching `μ` to deferred acceptance, then `μ` is blocked by a pair `(h, w)` with `h` not strictly preferring `μ`, and `w`'s partner in `μ` strictly preferring `μ`. | BRIDGE | Gale and Sotomayor (1985) [verify: attribution to Hwang] |
| `Market.withReport` | The market in which proposer `m` reports ranking `r` and everyone else reports truthfully. | DEFINITION | |
| `Market.strategyproof_proposers` | For every proposer and every ranking he might report instead, his true ranking puts his truthful deferred-acceptance partner at least as high as the partner he obtains by misreporting (others reporting the rankings in the market). | BRIDGE | Dubins and Freedman (1981); Roth (1982) |

Not covered: coalitional manipulation by groups of proposers (Dubins and Freedman also prove a group
version); manipulation by receivers (Roth 1982 shows no stable mechanism is strategy-proof for all
individuals; not formalised here).

Sources: L. E. Dubins and D. A. Freedman (1981), "Machiavelli and the Gale–Shapley algorithm", *American
Mathematical Monthly* 88(7), 485–494; A. E. Roth (1982), "The economics of matching: stability and
incentives", *Mathematics of Operations Research* 7(4), 617–628; D. Gale and M. Sotomayor (1985), "Some
remarks on the stable matching problem", *Discrete Applied Mathematics* 11(3), 223–232. Prior art: the
Isabelle AFP entry `Stable_Matching` (Gammie) mechanises strategy-proofness results in the more general
matching-with-contracts setting, including truthful revelation as a dominant strategy for the proposing
side [verify: scope]. A web search on 9 Dec 2026 found no Lean formalisation of this result; the Lean
package `hwatheod/galeShapley` was not opened to check.

## 7. Social choice: May's theorem (`FortyTwo.Economics.May`)

Setting. Finitely many voters, two alternatives; each vote and the social verdict is `+1`, `0` or `-1`
(`SignType`). `F` is a total function on all profiles (May's decisiveness).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Anonymous`, `Neutral`, `PositivelyResponsive`, `majority`, `count` | Invariance under permuting voters; reversing all votes reverses the verdict; a non-negative verdict becomes `+1` when votes move up; majority = sign of the vote total; number of voters casting a vote. | DEFINITION | May (1952) |
| `exists_perm_of_count_eq` | Profiles with equal vote counts differ by a permutation of voters. | PROVED (helper) | |
| `may_theorem` | A group decision function is anonymous, neutral and positively responsive iff it is majority rule. | BRIDGE | May (1952) |

Source: K. O. May (1952), "A set of independent necessary and sufficient conditions for simple majority
decision", *Econometrica* 20(4), 680–684. Prior art: listed in Mathlib's `docs/1000.yaml` without a
formalisation; a Coq formalisation by K. H. Li ("Formalizing May's Theorem", arXiv 2210.05342, 2022);
the Isabelle AFP entry `SenSocialChoice` has a section on May's conditions [verify: scope]. A web
search on 9 Dec 2026 found no Lean formalisation. Independence of the three conditions (May's
"independent") is not formalised.
