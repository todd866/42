# Economics: classical results in Lean 4

Library: `lean/FortyTwo/Economics/` (aggregator `lean/FortyTwo/Economics.lean`). Every module
imports Mathlib only. Each result below is a classical theorem stated faithfully in a finite
setting and proved without `sorry`, `axiom` or `native_decide`; `#print axioms` on each headline
theorem shows only `propext`, `Classical.choice` and `Quot.sound`.

Labels: PROVED (the Lean statement is the sentence in the table), PROVED-WEAKER (what is missing
is said), CONDITIONAL (premises listed), DEFINITION, ILLUSTRATION, NAMED PREMISE, THESIS, BRIDGE.
Where a classical theorem is re-proved here, it is labelled PROVED and the source is cited beside
it; the citation says where the result comes from, not that the source's own proof is reproduced.

Individuals act throughout: bidders, reporters, proposers, voters, buyers and sellers are
individual people.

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
| `secondPrice_truthful_dominant` | For every admissible tie-break, every bidder, every profile of the others' bids and every alternative bid, bidding one's value gives at least the utility of the alternative. | PROVED | Vickrey (1961) |
| `secondPrice_truthful_strictly_better_somewhere` | With at least two bidders, for every bid other than one's value there is a profile of the others' bids against which truthful bidding is strictly better (under every admissible tie-break). With the line above: truthful bidding is weakly dominant in the strict textbook sense. | PROVED | Vickrey (1961) |
| `welfare`, `welfareOthers`, `IsEfficient` | Reported welfare; welfare of the others; an efficient rule picks a reported-welfare maximiser. | DEFINITION | |
| `exists_efficient_rule` | An efficient choice rule exists for every finite nonempty outcome set. | PROVED | |
| `others`, `grovesPayment`, `grovesUtility` | Groves payment of `i` = an arbitrary term of the *others'* reports (its argument type excludes `i`'s report) minus the others' reported welfare at the chosen outcome; quasi-linear utility. | DEFINITION | Groves (1973) |
| `groves_truthful_dominant` | For every efficient rule and every Groves payment scheme, truthful reporting is a dominant strategy: for every report profile of the others and every misreport, the true valuation gives at least as much utility. | PROVED | Groves (1973) |
| `clarkePivot`, `vcgPayment` | Clarke pivot term: the others' best achievable reported welfare; the VCG payment. | DEFINITION | Clarke (1971) |
| `vcg_truthful_dominant` | VCG (efficient rule, Clarke-pivot payments) is dominant-strategy truthful. | PROVED | Vickrey (1961), Clarke (1971), Groves (1973) |
| `vcg_payment_nonneg` | Under the Clarke pivot every payment is non-negative. | PROVED | Clarke (1971) |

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
incentive properties [verify]. No Lean formalisation was found in searches on 9 Dec 2026. This
module is an independent re-proof.
