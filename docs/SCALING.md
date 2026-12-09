# Scaling: group size under time budgets, hierarchy and codes

Lean: `lean/Anthro/Scaling/` (aggregator `Anthro.Scaling`). Persons keep ties, carry codes and
spend time; groups, ranks and layers are descriptions of who is tied to whom, not agents.

Sources:

- R. I. M. Dunbar (1993), "Coevolution of neocortical size, group size and language in humans",
  *Behavioral and Brain Sciences* 16(4):681–694, doi 10.1017/S0140525X00032325.
- W.-X. Zhou, D. Sornette, R. A. Hill and R. I. M. Dunbar (2005), "Discrete hierarchical
  organization of social group sizes", *Proceedings of the Royal Society B* 272:439–444,
  doi 10.1098/rspb.2004.2970.

Related modules on the public 42 main tree, cited by path and not imported (they are not in
this folder's build): `lean/Anthro/Demography/TimeBudget.lean` (one-to-one and broadcast tie
capacity), `lean/Anthro/Codes/CodeSubstitution.lean` (role codes in place of ties),
`lean/Anthro/Codes/MeasuredFlatness.lean` (a status measure that ignores a coordinate).
`Anthro.Badge` (reliable badges) is in this build and treats the signalling side of codes.

**Divergences from the target statements.**

1. Codes: the target was "unbounded once `κ < τ·(term)`". With a fixed per-person code cost,
   the exact condition for unbounded size is `κ ≤ T` (`all_code_feasible_iff`). The term
   `N - 1` enters the cost comparison instead: the universal code is cheaper per person than
   flat ties iff `κ < τ·(N - 1)` (`code_cheaper_iff`), and above the flat bound any feasible
   code is cheaper (`beyond_flat_code_cheaper`).
2. Hierarchy: cohesion changes meaning. Flat cohesion is every pair tied; hierarchical cohesion
   is connection through chains of ties of length at most `2d`. The tie structure is counted
   level by level (`ties`), not built as a graph, so connectivity is stated, not proved. A ring
   with two ties each is also unbounded under the budget; what a hierarchy adds is short chains.
3. Layers: the constant ratio is exact for layer increments; for cumulative circles, which is
   what Zhou et al. measure, it holds only in the limit, approached from above.

## 1. The flat bound and hierarchy (`FlatBound.lean`)

Time `T ≥ 0` per period; a tie costs `τ > 0` per period to each of its two persons.

| Declaration | Statement | Label |
|---|---|---|
| `FlatFeasible` | A flat group of `N` (everyone tied to everyone) is within budget: `(N - 1)τ ≤ T` | DEFINITION |
| `flat_feasible_iff`, `flat_max` | A flat group of `N ≥ 1` is within budget iff `N ≤ ⌊T/τ⌋ + 1`; the maximum is exactly `⌊T/τ⌋ + 1` (the flat special case of the time-budget bound) | BRIDGE (Dunbar 1993) |
| `Person`, `treeSize` | Persons of a `b`-ary hierarchy of depth `d` (a level and a path from the top); `1 + b + ⋯ + b^d` | DEFINITION |
| `ties`, `TreeFeasible` | A person at level `i` keeps a tie to their superior (if `i > 0`) and to `b` subordinates (if `i < d`); everyone within budget | DEFINITION |
| `card_person` | The hierarchy has exactly `treeSize b d` persons | PROVED |
| `treeSize_mul`, `treeSize_succ` | `(b - 1)·treeSize b d + 1 = b^(d+1)`, i.e. `(b^(d+1) - 1)/(b - 1)` persons; one more level gives `b·treeSize + 1` | BRIDGE (geometric series) |
| `pow_le_treeSize`, `treeSize_mono` | `b^d ≤ treeSize b d`; size grows with depth | PROVED |
| `ties_le`, `tree_feasible_of` | Every person keeps at most `b + 1` ties, so `(b + 1)τ ≤ T` puts the hierarchy within budget at every depth | PROVED |
| `tree_feasible_iff`, `widest_span` | For `d ≥ 2`, within budget iff `(b + 1)τ ≤ T`, iff `b + 1 ≤ ⌊T/τ⌋` | PROVED |
| `card_person`, `tree_feasible_of` (together) | A hierarchy of `(b^(d+1) - 1)/(b - 1)` persons is cohesive under the same per-person budget; cohesion here is the per-person budget only, connectivity through chains is not formalised | PROVED-WEAKER |
| `tree_reaches` | For `b ≥ 2` within budget, depth `⌈log_b N⌉` reaches any target size `N` | PROVED |
| `tree_flat_ratio` | Within budget, hierarchy size over the flat maximum is exactly `(b^(d+1) - 1)/((b - 1)(⌊T/τ⌋ + 1))`: exponential in depth against linear in `T/τ` | PROVED |
| `tree_beats_flat` | With `⌊T/τ⌋ ≥ 3` and the widest span, every depth `d ≥ 2` gives a feasible hierarchy strictly larger than the flat maximum | PROVED |
| `tree_beats_flat_tight` | At `⌊T/τ⌋ = 2` depth two only equals the flat maximum, so `3` is tight | ILLUSTRATION |
| Reading | The time-budget group-size limit is the flat, code-free special case of human group size | THESIS |

## 2. Codes substitute for ties (`Codes.lean`)

Persons in `H` carry a shared code (a marker, rank or title) at cost `κ`; two code-holders
cooperate without a tie; every other pair needs one.

| Declaration | Statement | Label |
|---|---|---|
| `load`, `Feasible` | A holder spends `κ + τ·|outside H|`; anyone else spends `τ(N - 1)`; everyone within `T` | DEFINITION |
| `all_code_feasible_iff` | With everyone holding the code, the group is within budget iff `κ ≤ T`, for every `N ≥ 1` | PROVED |
| `code_unbounded` | If `κ ≤ T` there are groups within budget of every size | PROVED |
| `no_code_iff_flat` | With nobody holding the code, feasibility is the flat bound | PROVED |
| `code_cheaper_iff` | The universal code costs a person less than flat ties iff `κ < τ(N - 1)` | ILLUSTRATION |
| `beyond_flat_iff` | Above the flat bound, a group is within budget iff everyone holds the code and `κ ≤ T`: a partial code does not help | PROVED |
| `beyond_flat_code_cheaper` | Above the flat bound, a feasible code is cheaper per person than ties | PROVED |
| Reading | Shared markers, ranks and titles are how human groups grow past the size personal ties allow | THESIS |

## 3. Measured-flat is not flat (`MeasuredFlat.lean`)

`n + 1` persons. An observer samples a nonempty set `S` of pairs of distinct persons and records
which are tied.

| Declaration | Statement | Label |
|---|---|---|
| `flat`, `hier`, `IsSuperior`, `census`, `star` | All pairs tied; each person but the top tied to a superior of smaller index; the census `G ∩ S`; one person tied to all | DEFINITION |
| `star_isSuperior` | The star is a superior map, so hierarchies exist for every `n` | ILLUSTRATION |
| `hier_card`, `hier_sub_flat` | A hierarchy on `n + 1` persons has exactly `n` ties, all between distinct persons | PROVED |
| `flat_card` | The flat group has `C(n + 1, 2)` ties | BRIDGE (pairs count) |
| `indistinguishable_iff` | The exact sampling condition: the hierarchy's census on `S` equals the flat group's iff `S ⊆ hier p` | PROVED |
| `exists_indistinguishable` | Every hierarchy reads as flat on some nonempty sample of `n` pairs | PROVED |
| `large_sample_detects` | Every sample of more than `n` pairs tells hierarchy from flat | PROVED |
| `count_indistinguishable` | Of the `C(C(n+1, 2), s)` samples of `s` pairs, exactly `C(n, s)` read as flat; under uniform sampling that ratio is the chance of recording the hierarchy as flat | PROVED |
| `hier_ne_flat` | For `n ≥ 2` the hierarchy is not the flat group | PROVED |
| Reading | Some human groups recorded as flat and egalitarian are hierarchical in the ties not sampled | THESIS |

## 4. Nested layers (`Layers.lean`)

Equal time `B > 0` per layer; a tie in layer `k` costs `τ₀/r^k` (`r > 1`).

| Declaration | Statement | Label |
|---|---|---|
| `cost`, `layer`, `circle` | Cost per tie in layer `k`; layer size `B / cost`; cumulative circle up to layer `k` | DEFINITION |
| `layer_eq`, `layer_max` | Layer `k` holds at most `B r^k/τ₀` ties within its budget, and that is attained | PROVED |
| `layer_ratio` | Each layer is exactly `r` times the one inside it | PROVED |
| `cumulative_closed` | The circle up to layer `k` has `(B/τ₀)(r^(k+1) - 1)/(r - 1)` | BRIDGE (geometric series) |
| `cumulative_ratio`, `ratio_eq` | Successive circles have ratio exactly `(r^(k+2) - 1)/(r^(k+1) - 1) = r + (r - 1)/(r^(k+1) - 1)` | PROVED |
| `cumulative_ratio_gt`, `cumulative_ratio_tendsto` | That ratio always exceeds `r` and tends to `r` | PROVED |
| `layer_ratio`, `cumulative_ratio_tendsto` (together) | Nested circles scale by a constant ratio: exact for layers, only in the limit for circles (cf. Zhou et al. 2005) | PROVED-WEAKER |
| Reading | The observed ratio of about 3 between circles reflects a geometric decay in the time cost of a tie with emotional distance | THESIS |

## Label counts

Counted by table row: PROVED 22 · PROVED-WEAKER 2 · BRIDGE 4 · DEFINITION 6 · ILLUSTRATION 3 · THESIS 4
