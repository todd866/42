# Saturation of coordination

Library: `lean/Signalling/Games/Coordination/SaturationThreshold.lean`.
Build target: `cd lean && nice -n 10 lake build Signalling.Games.Coordination.SaturationThreshold`.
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

Labels: **PROVED** means the Lean statement is the sentence in the row. **ILLUSTRATION**
specialises or renames a proved fact and is not a new identification. **DEFINITION** is a
function or a predicate. **THESIS** is a reading, not a theorem.

## Where this runs counter to the program's ontology

Threshold models and the coordination-failure models they sit next to treat the population as one
participation count, often updated in a single round. That count is a low-dimensional record of
who acted. Some of the same literature writes a firm as the decision maker. The reading that a
real society tips when that record is full is not a theorem.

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
| `extraCoordinator_marginal_one_below` | One more coordinator raises the payoff by `1` while the new total is at or below capacity. | PROVED | `saturatedCoordPayoff_below` |
| `extraCoordinator_marginal_zero_above` | One more coordinator leaves the payoff unchanged once participation is at or above capacity. | PROVED | `marginal_zero_above` |
| `marginalPayoff_kink` | The marginal payoff is `1` on a step that stays at or below capacity, and `0` on a step that starts at or above capacity. | PROVED | The kink in the payoff the best response reads |
| `saturationPoint_unique` | A point with slope `1` below and slope `0` above is the capacity. | PROVED | |
| `saturationPoint_eq_capacity` | The infimum of `{x | AtSaturation C x}` equals `C`. | PROVED | `csInf_Ici` after `atSaturation_iff` |
| `matchedPayoff_below`, `matchedPayoff_above` | Unfold `Coordination.u` (the diagonal entry `d i`) and apply the saturated-payoff lemmas. | ILLUSTRATION | `Signalling.Games.Coordination.u` |
| `saturatedMatch_pureNE` | Saturation is used only to obtain a positive diagonal. Any positive diagonal has the same pure Nash conclusion. | ILLUSTRATION | `Coordination.pureNE_iff` |
| `specie_iff_atSaturation` | Renames `specie_bestResponse_iff` via `atSaturation_iff`. It does not identify `personPayoff` with `saturatedCoordPayoff`. | ILLUSTRATION | `HardeningGame.specie_bestResponse_iff` |
| `tipping_eq_saturation_of_threshold` | If `G.tippingFraction ≤ x` agrees with `AtSaturation C x` for every real `x`, then the two reals are equal. | PROVED | Hypothesis is the cut agreement, not the equality |
| `threshold_holds_at_tippingFraction` | `atSaturation_iff` at capacity `G.tippingFraction`. | ILLUSTRATION | One-line specialisation |
| `tippingFraction_eq_saturationPoint` | Instantiates the kink's infimum at the arbitrary capacity `G.tippingFraction`. Does not derive the tipping fraction. | ILLUSTRATION | `saturationPoint_eq_capacity` |
| `tippingFraction_is_saturationPoint` | Instantiates the kink at the arbitrary capacity `G.tippingFraction`. The same kink holds for every real. | ILLUSTRATION | Does not derive the tipping fraction |

## Reading

THESIS, not proved. Nothing in the module says that a real society tips when a saturating record
of who coordinates is full.
