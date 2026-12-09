# Saturation of coordination

Library: `lean/Games/Coordination/SaturationThreshold.lean`.
Build target: `cd lean && nice -n 10 lake build Games.Coordination.SaturationThreshold`.
`#print axioms` on the headline theorems reports only `[propext, Classical.choice, Quot.sound]`.

Persons choose whether to coordinate, and persons in the hardening game choose credit or specie.
No firm and no state is an agent.

The coordination payoff is participation minus the overflow forced by
`Unification.Saturation.forcedLoad`. The module imports that file from `whole`
(`094c15ccb593c1104a89ef4ec34a12501c901742`) and uses its lemmas by name. It uses
`Signalling.Games.Coordination` (`u`, `pureNE_iff`) and
`FortyTwo.Economics.Hardening.Complementarity.HardeningGame` (`tippingFraction`,
`otherHardenFrac`, `personPayoff`, `specie_bestResponse_iff`). It does not define a second
tipping fraction.

Labels: **PROVED** means the Lean statement is the sentence in the row. **ILLUSTRATION** is a
one-line specialisation of a proved equivalence. **DEFINITION** is a function or a predicate.
**THESIS** is a reading, not a theorem.

## Where this runs counter to the program's ontology

Threshold models and the coordination-failure models they sit next to treat the population as one
participation count, often updated in a single round. That count is a low-dimensional record of
who acted. Some of the same literature writes a firm as the decision maker. What those models get
right, and what is proved here, is the shape of the payoff: below capacity one more coordinator
raises the payoff, and at capacity the marginal payoff drops to zero. The reading that a real
society tips when that record is full is not a theorem.

## Declarations

| Declaration | Statement in words | Label | Source / Notes |
|---|---|---|---|
| `saturatedCoordPayoff` | Payoff from coordination is `N - forcedLoad C N`. | DEFINITION | `Unification.Saturation.forcedLoad`, capacity first |
| `AtSaturation` | Participation has saturated when that payoff equals the capacity. | DEFINITION | |
| `marginalPayoff` | Difference quotient of the coordination payoff between two participation levels. | DEFINITION | |
| `IsSaturationPoint` | Slope `1` below the point and slope `0` above it. | DEFINITION | |
| `saturatedCoordPayoff_below` | At or below capacity the payoff equals participation. | PROVED | `forcedLoad_eq_zero_of_le` |
| `saturatedCoordPayoff_above` | At or above capacity the payoff equals the capacity. | PROVED | `forcedLoad_eq_sub_of_ge` |
| `atSaturation_iff` | The payoff equals capacity iff participation is at or above capacity. | PROVED | The two lemmas above |
| `saturatedCoordPayoff_hasDerivAt_lt` | Below capacity the derivative is `1`. | PROVED | `forcedLoad_hasDerivAt_lt` |
| `saturatedCoordPayoff_hasDerivAt_gt` | Above capacity the derivative is `0`. | PROVED | `forcedLoad_hasDerivAt_gt` |
| `saturatedCoordPayoff_not_differentiableAt` | The payoff is not differentiable at capacity. | PROVED | `forcedLoad_not_differentiableAt` |
| `marginal_zero_above` | At or above capacity the payoff does not change with participation. | PROVED | `forcedLoad_slope_above` |
| `extraCoordinator_marginal_one_below` | One more coordinator raises the payoff by `1` while the new total is at or below capacity. | PROVED | cf. Cooper and John 1988; Granovetter 1978. [verify] |
| `extraCoordinator_marginal_zero_above` | One more coordinator leaves the payoff unchanged once participation is at or above capacity. | PROVED | Same sources. [verify] |
| `marginalPayoff_kink` | The marginal payoff is `1` on a step that stays at or below capacity, and `0` on a step that starts at or above capacity. | PROVED | The kink in the payoff the best response reads |
| `saturationPoint_unique` | A point with slope `1` below and slope `0` above is the capacity. | PROVED | |
| `saturationPoint_eq_capacity` | The infimum of saturated participation levels equals the capacity. | PROVED | `csInf_Ici` after `atSaturation_iff` |
| `matchedPayoff_below`, `matchedPayoff_above` | On a matched profile whose diagonal payoff is the saturated payoff, `Coordination.u` equals participation below capacity and equals capacity above it. | PROVED | `Signalling.Games.Coordination.u` |
| `saturatedMatch_pureNE` | If every diagonal payoff is a positive saturated payoff at or below capacity, every matched profile is a pure Nash equilibrium. | PROVED | `Coordination.pureNE_iff` |
| `specie_iff_atSaturation` | Specie is a weak best response iff the fraction of other hardeners has saturated the coordination payoff at capacity `G.tippingFraction`. | PROVED | `HardeningGame.specie_bestResponse_iff` |
| `tipping_eq_saturation_of_threshold` | If a person tips at exactly the levels where the payoff has reached capacity `C`, the tipping fraction equals `C`. | PROVED | Hypothesis is the cut agreement, not the equality |
| `threshold_holds_at_tippingFraction` | `atSaturation_iff` at capacity `G.tippingFraction`. | ILLUSTRATION | One-line specialisation |
| `tippingFraction_eq_saturationPoint` | The infimum of participation levels that have saturated at capacity `G.tippingFraction` equals `G.tippingFraction`. | PROVED | `saturationPoint_eq_capacity` |
| `tippingFraction_is_saturationPoint` | `G.tippingFraction` is a saturation point of the coordination payoff, and the payoff is not differentiable there. | PROVED | The kink sits on the tipping fraction |

## Reading

THESIS, not proved. Nothing in the module says that a real society tips when a saturating record
of who coordinates is full.
