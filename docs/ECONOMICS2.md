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
