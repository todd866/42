# Scaling: group size under time budgets, hierarchy and codes

Lean: `lean/Anthro/Scaling/` (aggregator `Anthro.Scaling`). Persons keep ties, carry codes and
spend time; groups, ranks and layers are descriptions of who is tied to whom, not agents.

Sources:

- R. I. M. Dunbar (1993), "Coevolution of neocortical size, group size and language in humans",
  *Behavioral and Brain Sciences* 16(4):681–694, doi 10.1017/S0140525X00032325.
- W.-X. Zhou, D. Sornette, R. A. Hill and R. I. M. Dunbar (2005), "Discrete hierarchical
  organization of social group sizes", *Proceedings of the Royal Society B* 272:439–444,
  doi 10.1098/rspb.2004.2970. Its abstract reports a preferred scaling ratio between human
  group sizes close to three.

Related modules of the 42 main tree are restated here rather than reused, since they are
outside this folder's build: the Demography time-budget module (one-to-one and broadcast tie
capacity), the Codes code-substitution module (role codes in place of ties) and the Codes
measured-flatness module (a status measure that ignores a coordinate). `Anthro.Badge`
(reliable badges) is in this build and treats the signalling side of codes.

## Scope and limits

1. Codes: with a fixed per-person code cost `κ`, the exact condition for groups of every size is
   `κ ≤ T` (`all_code_feasible_iff`). The comparison with ties carries the factor `N - 1`: the
   universal code is cheaper per person than flat ties iff `κ < τ·(N - 1)`
   (`code_cheaper_iff`). In the form `κ < τ·⌊T/τ⌋` (the code costs less than the ties of a
   largest flat group) it is a sufficient condition (`code_unbounded_of_lt`).
2. Hierarchy: cohesion changes meaning. Flat cohesion is every pair tied; hierarchical cohesion
   is connection through chains of ties of length at most `2d`. The tie structure is counted
   level by level (`ties`), not built as a graph, so connectivity is stated, not proved.
3. Layers: the constant ratio is exact for layer increments; for cumulative circles, which are
   what Zhou et al. measure, it holds only in the limit, approached from above.

## Where this runs counter to the program's ontology

* **A time-budget cap on group size bounds flat all-pairs bonding only.** The bound
  `N ≤ ⌊T/τ⌋ + 1` (`flat_feasible_iff`) is the capacity of a group in which every person keeps
  a tie to every other. It says nothing about groups held together by ranks, titles, shared
  codes or chains of ties, and `hierarchy_cohesive`, `tree_flat_ratio` and `beyond_flat_iff`
  show exactly how far past the flat bound such groups reach under the same budget. Reading
  `⌊T/τ⌋ + 1` as a limit on human group size is therefore a statement about one tie structure,
  not about people.
* **Flat pairwise interaction as the baseline.** The model counts ties as pairwise, equal-cost
  and fixed per period. Persons are high-dimensional agents and a tie is a low-dimensional
  record of what passes between them; the cost `τ` is a proxy for that. The results hold inside
  the proxy.
* **Layers by geometric cost decay.** The nested-layer ratio is derived from a stipulated cost
  law, so it is a consequence of that law and not an independent account of the observed ratio.
* **What the source gets right.** Social time is finite, and a flat group's capacity is linear
  in `T/τ`. The formalisation keeps that result and shows that hierarchy and codes change the
  scaling, as the empirical literature on nested group sizes also suggests.

   level by level (`ties`), not built as a graph, so connectivity is stated, not proved. A ring
   with two ties each is also unbounded under the budget; what a hierarchy adds is short chains.
3. Layers: the constant ratio is exact for layer increments; for cumulative circles, which are
   what Zhou et al. measure, it holds only in the limit, approached from above.

## 1. The flat bound and hierarchy (`FlatBound.lean`)

Time `T ≥ 0` per period; a tie costs `τ > 0` per period to each of its two persons.

| Declaration | Statement | Label |
|---|---|---|
| `FlatFeasible` | A flat group of `N` (everyone tied to everyone) is within budget: `(N - 1)τ ≤ T` | DEFINITION |
| `flat_feasible_iff`, `flat_max` | A flat group of `N ≥ 1` is within budget iff `N ≤ ⌊T/τ⌋ + 1`; the maximum is exactly `⌊T/τ⌋ + 1`. The flat special case of the time-budget capacity `⌊T/τ⌋` applied to `N - 1` ties | BRIDGE (Demography time-budget module; model of Dunbar 1993) |
| `Person`, `treeSize` | Persons of a `b`-ary hierarchy of depth `d` (a level and a path from the top); `1 + b + ⋯ + b^d` | DEFINITION |
| `ties`, `TreeFeasible` | A person at level `i` keeps a tie to their superior (if `i > 0`) and to `b` subordinates (if `i < d`); everyone within budget | DEFINITION |
| `card_person` | The hierarchy has exactly `treeSize b d` persons | PROVED |
| `treeSize_mul`, `treeSize_succ` | For `b ≥ 1`, `(b - 1)·treeSize b d + 1 = b^(d+1)` (for `b ≥ 2` this is `(b^(d+1) - 1)/(b - 1)` persons; at `b = 1` the quotient is undefined and there are `d + 1`); one more level gives `b·treeSize + 1` | BRIDGE (geometric series) |
| `tree_feasible_of` | Every person keeps at most `b + 1` ties (`ties_le`), so `(b + 1)τ ≤ T` puts the hierarchy within budget at every depth | PROVED |
| `tree_feasible_iff`, `widest_span` | For `d ≥ 2`, within budget iff `(b + 1)τ ≤ T`, iff `b + 1 ≤ ⌊T/τ⌋` | PROVED |
| `hierarchy_cohesive` | For `b ≥ 1` under `(b + 1)τ ≤ T` the hierarchy, of size fixed by `(b - 1)·size + 1 = b^(d+1)`, is within everyone's budget; cohesion is the per-person budget only, connection through chains is not formalised | PROVED-WEAKER |
| `treeSize_mul`, `treeSize_succ` | `(b - 1)·treeSize b d + 1 = b^(d+1)`, i.e. `(b^(d+1) - 1)/(b - 1)` persons; one more level gives `b·treeSize + 1` | BRIDGE (geometric series) |
| `tree_feasible_of` | Every person keeps at most `b + 1` ties (`ties_le`), so `(b + 1)τ ≤ T` puts the hierarchy within budget at every depth | PROVED |
| `tree_feasible_iff`, `widest_span` | For `d ≥ 2`, within budget iff `(b + 1)τ ≤ T`, iff `b + 1 ≤ ⌊T/τ⌋` | PROVED |
| `hierarchy_cohesive` | Under `(b + 1)τ ≤ T` the hierarchy of `(b^(d+1) - 1)/(b - 1)` persons is within everyone's budget; cohesion is the per-person budget only, connection through chains is not formalised | PROVED-WEAKER |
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
| `load`, `Feasible` | A holder spends `κ` plus `τ` per person outside `H`; anyone else spends `τ(N - 1)`; everyone within `T` | DEFINITION |
| `all_code_feasible_iff`, `code_unbounded` | With everyone holding the code, the group is within budget iff `κ ≤ T`, for every `N ≥ 1`; so `κ ≤ T` gives groups of every size | ILLUSTRATION |
| `no_code_iff_flat` | With nobody holding the code, feasibility is the flat bound | ILLUSTRATION |
| `code_cheaper_iff` | The universal code costs a person less than flat ties iff `κ < τ(N - 1)` | ILLUSTRATION |
| `code_unbounded_of_lt` | If `κ < τ·⌊T/τ⌋` there are groups within budget of every size | PROVED |
| `beyond_flat_iff` | Above the flat bound, a group is within budget iff everyone holds the code and `κ ≤ T`: a partial code does not help | PROVED |
| `beyond_flat_code_cheaper` | Above the flat bound, a feasible code is cheaper per person than ties | PROVED |
| Reading | Shared markers, ranks and titles are how human groups grow past the size personal ties allow | THESIS |

## 3. Measured-flat is not flat (`MeasuredFlat.lean`)

`n + 1` persons. An observer samples a set `S` of pairs of distinct persons and records which
are tied.

| Declaration | Statement | Label |
|---|---|---|
| `flat`, `hier`, `IsSuperior`, `census`, `star` | All pairs tied; each person but the top tied to a superior of smaller index; the census `G ∩ S`; one person tied to all | DEFINITION |
| `star_isSuperior` | The star is a superior map, so hierarchies exist for every `n` | ILLUSTRATION |
| `hier_card`, `hier_sub_flat` | A hierarchy on `n + 1` persons has exactly `n` ties, all between distinct persons | PROVED |
| `flat_card` | The flat group has `C(n + 1, 2)` ties | BRIDGE (pairs count) |
| `indistinguishable_iff` | The exact sampling condition: the hierarchy's census on `S` equals the flat group's iff `S ⊆ hier p` | PROVED |
| `measured_flat` | For `n ≥ 2` every hierarchy differs from the flat group and reads as flat on some nonempty sample of `n` pairs | PROVED |
| `large_sample_detects` | Every sample of more than `n` pairs tells hierarchy from flat | PROVED |
| `count_indistinguishable` | Of the `C(C(n+1, 2), s)` samples of `s` pairs, exactly `C(n, s)` read as flat; under uniform sampling that ratio is the chance of recording the hierarchy as flat | PROVED |
| Reading | Some human groups recorded as flat and egalitarian are hierarchical in the ties not sampled | THESIS |

## 4. Nested layers (`Layers.lean`)

Equal time `B > 0` per layer; a tie in layer `k` costs `τ₀/r^k` (`r > 1`).

| Declaration | Statement | Label |
|---|---|---|
| `cost`, `layer`, `circle` | Cost per tie in layer `k`; layer size `B / cost`; cumulative circle up to layer `k` | DEFINITION |
| `layer_max` | Layer `k` holds at most `B r^k/τ₀` ties within its budget, and that is attained | PROVED |
| `layer_ratio` | Each layer is exactly `r` times the one inside it (the stipulated cost ratio, inverted) | ILLUSTRATION |
| `cumulative_closed` | The circle up to layer `k` has `(B/τ₀)(r^(k+1) - 1)/(r - 1)` | BRIDGE (geometric series) |
| `cumulative_ratio` | Successive circles have ratio exactly `(r^(k+2) - 1)/(r^(k+1) - 1)` | PROVED |
| `cumulative_ratio_gt`, `cumulative_ratio_tendsto` | That ratio always exceeds `r` and tends to `r` | PROVED |
| `nested_ratio` | Nested circles from a per-layer time budget with geometric cost decay scale by a constant ratio `r`: exact for layers, only in the limit for circles (cf. Zhou et al. 2005) | PROVED-WEAKER |
| Reading | The observed ratio close to three between human group sizes reflects a geometric decay in the time cost of a tie with social distance | THESIS |

## Label counts

Counted by table row: PROVED 17 · PROVED-WEAKER 2 · BRIDGE 4 · DEFINITION 6 · ILLUSTRATION 6 · THESIS 4
