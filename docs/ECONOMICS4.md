# Economics, part 4: closing gaps; bargaining, cooperative games, reputation

Continues `docs/ECONOMICS.md`, `ECONOMICS2.md` and `ECONOMICS3.md`. Library:
`lean/FortyTwo/Economics/` (aggregator `lean/FortyTwo/Economics.lean`; every module is listed in
`lean/FortyTwoAudit.lean`). No `sorry`, `axiom` or `native_decide`; `#print axioms` on each
headline theorem shows only `propext`, `Classical.choice` and `Quot.sound`. Labels as before:
**BRIDGE** = classical result, stated faithfully and re-proved; **PROVED** = new as stated here;
DEFINITION; PROVED-WEAKER; CONDITIONAL; NAMED PREMISE; ILLUSTRATION; THESIS. Individuals act
throughout: depositors, traders, bargainers, players, buyers, managers and owners. Firms and banks
are arrangements among persons, never agents.

## 1. Deposit insurance financed by a withdrawal tax (`FortyTwo.Economics.BankRuns`, extended)

Closes the gap left in `ECONOMICS3.md` section 2, where insurance was only modelled by
guaranteed payoffs. The tax is withheld at source: a withdrawer's claim `r₁` is reduced by
`tax f = r₁ - λ r₁ / f` when the fraction withdrawing is `f > λ` (zero for `f ≤ λ`), so only the
net amount is liquidated and the rest stays invested for those who wait. Both payoffs are then
computed from this accounting.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `tax`, `earlyTax`, `liquidated`, `lateTax`, `RunEqTax` | The withdrawal tax; after-tax date-1 receipt; amount liquidated; date-2 receipt of those who wait; self-fulfilling run under the tax. | DEFINITION | Diamond and Dybvig (1983) |
| `liquidated_eq` | For `f ≥ λ`, exactly `λ r₁` is liquidated whatever `f`. | PROVED (helper) | |
| `tax_insurance_eliminates_run` | If `λ r₁ < 1` and `r₁ < R(1 - λ r₁)/(1 - λ)`, then at every `λ ≤ f < 1` waiting is strictly better than withdrawing; no self-fulfilling run exists; at `f = λ` nobody is taxed and waiting is strictly better (no-run is an equilibrium). | BRIDGE | Diamond and Dybvig (1983), section on deposit insurance [verify: their tax is on all date-1 wealth] |

Limits. Diamond and Dybvig levy the tax on date-1 wealth and use the revenue to pay those who
wait; withholding at source is an equivalent accounting only if the tax revenue earns the long
return `R`, as the un-liquidated investment does here. The impatient are taxed too when `f > λ`
(as in their scheme). The earlier `insurance_eliminates_run` remains an ILLUSTRATION.
