# Economics, part 2: incentives, auctions, trade

Continues `docs/ECONOMICS.md`. Library: `lean/FortyTwo/Economics/` (aggregator
`lean/FortyTwo/Economics.lean`; every module is listed in `lean/FortyTwoAudit.lean`). No `sorry`,
`axiom` or `native_decide`; `#print axioms` on each headline theorem shows only `propext`,
`Classical.choice` and `Quot.sound`.

Labels (convention from 9 Dec 2026 on): **BRIDGE** = a classical published result, stated
faithfully and re-proved here (the source is cited beside it); **PROVED** = a statement that is new
as stated here (a discrete counterpart, a counterexample, a corollary or a helper lemma);
DEFINITION; PROVED-WEAKER; CONDITIONAL; NAMED PREMISE; ILLUSTRATION; THESIS. `[verify]` marks
bibliographic details (theorem numbers, attributions, scope of other formalisations) not checked
against the source. Individuals act throughout: voters, bidders, buyers, sellers, workers.

## 1. Gibbard–Satterthwaite (`FortyTwo.Economics.GibbardSatterthwaite`)

Setting. Finitely many voters, finitely many alternatives (at least three), strict preferences
(`Arrow.Linear`), full domain. A social choice function `f` picks one alternative per profile.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `StrategyProof`, `Onto`, `IsDictatorial` | No voter gains (by her true order) from misreporting; every alternative is chosen at some profile; some voter always gets her top alternative. | DEFINITION | Gibbard (1973), Satterthwaite (1975) |
| `liftTop`, `liftP`, `pair`, `swf` | Lifting a set of alternatives to the top of each order (order kept inside and outside); the social weak order induced by `f`. | DEFINITION | |
| `linear_ext`, `liftTop_P_both`, `liftTop_P_in_out`, `liftP_pair_comm` | Extensionality of strict orders; the lifted order agrees with the original inside and outside the set and puts the set on top; lifting `{a, b}` is symmetric. | PROVED (helper) | |
| `monotone_one`, `monotone` | Strategy-proofness implies Maskin monotonicity (one voter; then all voters, one at a time). | PROVED (helper) | standard step [verify: Muller–Satterthwaite 1977] |
| `unanimous`, `pareto_ne`, `pick_lift`, `pick_restrict`, `pick_mem`, `pick_pair`, `nonempty_voters` | Onto + strategy-proof: unanimity; a Pareto-dominated alternative is never chosen; choices survive lifting; an onto rule on three alternatives has a voter. | PROVED (helper) | |
| `swf_P_iff`, `swf_pareto`, `swf_iia` | The induced social order prefers `a` to `b` iff `f` picks `a` after lifting `{a, b}`; it satisfies weak Pareto and IIA. | PROVED (helper) | |
| `gibbard_satterthwaite` | With at least three alternatives, every onto, strategy-proof social choice function is dictatorial. | BRIDGE | Gibbard (1973), Satterthwaite (1975) |
| `exists_top`, `top`, `top_spec` | Every strict order on a finite nonempty set has a top element. | PROVED (helper) / DEFINITION (`top`) | |
| `dictatorship_onto_strategyproof` | Every dictatorship is onto and strategy-proof (the hypotheses are consistent). | PROVED | |

Proof route: reduction to `FortyTwo.Economics.Arrow.arrow` (section 5 of `ECONOMICS.md`), not
Reny's joint proof. Sources: A. Gibbard (1973), "Manipulation of voting schemes: a general result",
*Econometrica* 41(4), 587–601; M. A. Satterthwaite (1975), "Strategy-proofness and Arrow's conditions",
*Journal of Economic Theory* 10(2), 187–217; P. J. Reny (2001), "Arrow's theorem and the
Gibbard–Satterthwaite theorem: a unified approach", *Economics Letters* 70(1), 99–105. Prior art:
Nipkow's Isabelle/HOL "Social choice theory in HOL" (2009) covers Gibbard–Satterthwaite [verify]; no
Lean formalisation was checked.

## 2. Bilateral trade: discrete counterparts of Myerson–Satterthwaite (`FortyTwo.Economics.BilateralTrade`)

Setting. One seller and one buyer (individuals). A direct mechanism sets a trade probability `q`, the
buyer's payment `pay` and the seller's receipt `receipt` as functions of reports. Weak budget
balance: `receipt ≤ pay`; exact: `receipt = pay`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Mechanism`, `buyerU`, `sellerU`, `Efficient`, `DSIC`, `ExPostIR`, `WeakBB` | Mechanism; ex post utilities; ex post efficiency; dominant-strategy IC; ex post IR; weak budget balance. | DEFINITION | |
| `no_dominant_strategy_efficient_trade` | If the possible values contain `s₁ < b₁ < s₂ < b₂`, no mechanism is ex post efficient, dominant-strategy IC, ex post IR and weakly budget balanced. | PROVED | counterpart of Myerson and Satterthwaite (1983) |
| `DiscreteMech`, `buyerInterim`, `sellerInterim`, `BIC`, `InterimIR`, `ExactBB`, `witness` | Two-type discrete problem with equally likely independent types; interim utilities; Bayesian IC; interim IR; exact balance; an explicit mechanism. | DEFINITION | |
| `bayesian_efficient_trade_exists_discrete` | With buyer values `{1, 3}` and seller values `{0, 2}` (overlapping), each equally likely, an ex post efficient, Bayesian IC, interim IR, exactly budget-balanced mechanism exists. | PROVED | consistent with Matsuo (1989) [verify] |

How this differs from Myerson–Satterthwaite (1983). Their theorem: independent values with
positive continuous densities on overlapping intervals; Bayesian IC, interim IR, budget balance and
ex post efficiency are incompatible. It is **not** proved here (it needs the payoff-equivalence
formula on an interval of types; the elementary half of that formula is in section 3). The two
discrete results bracket it: under the *stronger* requirements of dominant-strategy IC and ex post
IR, the impossibility holds for any value sets with `s₁ < b₁ < s₂ < b₂` and needs no prior; under
the *same* Bayesian requirements but with two-point value sets, it fails. So the continuity of the
type distribution is essential to their result.

Sources: R. B. Myerson and M. A. Satterthwaite (1983), "Efficient mechanisms for bilateral trading",
*Journal of Economic Theory* 29(2), 265–281; T. Matsuo (1989), *Journal of Economic Theory* 49(1),
189–194 [verify]; K. M. Hagerty and W. P. Rogerson (1987), "Robust trading mechanisms", *Journal of
Economic Theory* 42(1), 94–107 [verify].

## 3. Revenue equivalence; first-price versus second-price (`FortyTwo.Economics.RevenueEquivalence`)

Setting. Independent private values; each bidder's problem in an auction is summarised by an
interim mechanism on values in `[lo, hi]`: win probability `Q v`, expected payment `P v`. `IsIC` is
Bayesian incentive compatibility of truthful reporting. Types form a real interval (not a discrete
set): with finitely many types the payment is pinned down only within bounds, so equivalence fails.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `util`, `IsIC` | Interim utility; interim incentive compatibility on `[lo, hi]`. | DEFINITION | |
| `util_sandwich`, `diff_bound`, `eq_zero_of_le_div` | IC sandwiches utility differences between `(v-w)Q w` and `(v-w)Q v`; two IC payment rules with one `Q` differ in utility by at most `(v-w)(Q v - Q w)` between `w ≤ v`. | PROVED (helper) | |
| `payment_unique` | Two IC interim mechanisms with the same allocation and the same lowest-type payment have the same payment at every value. Proof by telescoping over `N` equal steps; no derivatives or integrals. | BRIDGE | Myerson (1981), Riley and Samuelson (1981) |
| `expected_revenue_eq` | Hence two auctions with the same interim allocations and lowest-type payments raise the same expected revenue under any value distributions supported on `[lo, hi]`. | BRIDGE | same |
| `c`, `clamp01`, `winProb` | Bid factor `m/(m+1) = (n-1)/n`; clamp to `[0,1]`; probability that all others bid below `x`. | DEFINITION | |
| `winProb_measure` | With `m ≥ 1` other bidders, values i.i.d. uniform on `[0,1]` and bids `c m · value`, the product measure of "all bid below `x`" equals `winProb m x`. | PROVED | |
| `key_ineq`, `winProb_of_mem`, `volume_Iio_inter`, `c_pos` | `(m+1) v y^m - m y^(m+1) ≤ v^(m+1)` (Bernoulli); auxiliary facts. | PROVED (helper) | |
| `firstPrice_equilibrium` | With `n = m+1 ≥ 2` uniform bidders, if the others bid `(n-1)/n` times their values, no bid beats `(n-1)/n · v` (symmetric Bayes–Nash equilibrium). | BRIDGE | Vickrey (1961) |
| `alloc`, `payFP`, `paySP`, `revenue` | Interim allocation `v^m`; first-price interim payment; second-price interim payment as `∫₀^v t · m t^(m-1) dt`; expected revenue `(m+1) ∫₀¹ P`. | DEFINITION | |
| `paySP_eq`, `firstPrice_IC`, `secondPrice_IC` | Closed form of `paySP`; both auctions are IC as interim mechanisms. | PROVED (helper) | |
| `firstPrice_secondPrice_payments_eq` | Revenue equivalence applied: the two interim payment rules agree on `[0,1]` (derived from `payment_unique`, not computed). | PROVED | |
| `firstPrice_revenue`, `secondPrice_revenue` | Both expected revenues equal `(n-1)/(n+1)`. | BRIDGE | Vickrey (1961) |

Limits, stated plainly. (1) `payment_unique` is the interim statement; the passage from an
auction's ex post rules to its interim `Q` and `P` is by definition, not formalised for general
auctions. (2) In `paySP`, the density `m t^(m-1)` of the highest of `m` uniform values is written
into the definition, not derived from the product measure (the first-price side does derive its win
probability from the product measure, in `winProb_measure`). (3) Uniqueness of the first-price
equilibrium is not proved.

Sources: R. B. Myerson (1981), "Optimal auction design", *Mathematics of Operations Research* 6(1),
58–73; J. G. Riley and W. F. Samuelson (1981), "Optimal auctions", *American Economic Review* 71(3),
381–392; W. Vickrey (1961), "Counterspeculation, auctions, and competitive sealed tenders",
*Journal of Finance* 16(1), 8–37. Prior art: no Lean formalisation of revenue equivalence was
found [verify]; Mathlib has none.

## 4. Ricardo's comparative advantage (`FortyTwo.Economics.Ricardo`)

Setting. Two goods, two countries, one factor (labour hours) and linear technology: workers in
`A` need `a₁`, `a₂` hours per unit of goods 1 and 2 and have `L_A` hours; in `B`, `b₁`, `b₂`,
`L_B`. `A` has the comparative advantage in good 1 when `a₁/a₂ ≤ b₁/b₂` (stated as
`a₁ b₂ ≤ a₂ b₁`). Autarky prices of good 1 in units of good 2 are `a₁/a₂` and `b₁/b₂`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Feasible` | A plan is non-negative and uses at most the available hours. | DEFINITION | |
| `specialisation_weakly_enlarges` | If `a₁ b₂ ≤ a₂ b₁`, every feasible world output is weakly exceeded in both goods by a feasible one in which `A` makes none of good 2 or `B` makes none of good 1. | BRIDGE | Ricardo (1817) |
| `specialisation_strictly_enlarges` | If `a₁ b₂ < a₂ b₁`, any feasible plan in which `A` makes some of good 2 and `B` some of good 1 is strictly beaten in both goods by another feasible plan. | BRIDGE | Ricardo (1817) |
| `value_le_specialised`, `exporter_gains` | At a price above its autarky ratio, a country's best production plan by value is full specialisation; one country's gains from trade. | PROVED (helper) | |
| `gains_from_trade` | If `a₁/a₂ < p < b₁/b₂`, each country specialising in its comparative-advantage good and trading at `p` can afford every bundle it could make alone, and strictly more of both goods than any autarky bundle containing some of its import good. | BRIDGE | Ricardo (1817) |

Limits. `gains_from_trade` is a per-country statement about budget sets at a given `p`; it does
not prove that `p` clears world markets (that depends on demand, which the linear model leaves
open). An autarky bundle with none of the import good cannot be strictly improved in both goods,
which is why the strict half needs some of that good.

Sources: D. Ricardo (1817), *On the Principles of Political Economy and Taxation*, ch. 7; standard
textbook treatment, e.g. Krugman, Obstfeld and Melitz, *International Economics* [verify: chapter].
Prior art: no Lean formalisation found [verify]; the arguments here are elementary linear arithmetic.

## 5. Samuelson's public-good condition, quasi-linear case (`FortyTwo.Economics.PublicGood`)

Setting. Finitely many individuals; a public good at level `G ≥ 0` made at constant marginal cost
`c` from a private good with total endowment `ω`; individual `i` has utility `x i + v i G`, and
private consumption may be any real number (unrestricted transfers).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Feasible`, `ParetoEfficient`, `surplus` | Feasibility; Pareto efficiency; total surplus `∑ v i G - c G`. | DEFINITION | |
| `pareto_maximises_surplus` | A Pareto-efficient allocation chooses a surplus-maximising level of the public good (otherwise share the extra surplus equally and everyone gains). | PROVED (helper) | standard |
| `samuelson_condition` | At a Pareto-efficient allocation with positive `G` and differentiable valuations, the sum of marginal valuations equals marginal cost. | BRIDGE | Samuelson (1954) |

Limits. Samuelson's condition is for general utilities, with marginal rates of substitution
evaluated at the efficient allocation; only the quasi-linear case, where the efficient level does
not depend on the distribution of private consumption, is proved. The second welfare theorem
(target 5's alternative) was not attempted.

Source: P. A. Samuelson (1954), "The pure theory of public expenditure", *Review of Economics and
Statistics* 36(4), 387–389. Prior art: no Lean formalisation found [verify].

## Label counts (this document)

BRIDGE 10 (`gibbard_satterthwaite`, `payment_unique`, `expected_revenue_eq`,
`firstPrice_equilibrium`, `firstPrice_revenue`, `secondPrice_revenue`,
`specialisation_weakly_enlarges`, `specialisation_strictly_enlarges`, `gains_from_trade`,
`samuelson_condition`); PROVED 5 (`dictatorship_onto_strategyproof`,
`no_dominant_strategy_efficient_trade`, `bayesian_efficient_trade_exists_discrete`,
`winProb_measure`, `firstPrice_secondPrice_payments_eq`); the rest are helpers and definitions as
labelled in the tables.
