# Networks: what is proved in Lean

Modules under `lean/Signalling/Games/`, imported by `Signalling.Games` and listed in
`exportedModules` in `lean/FortyTwoAudit.lean`. Each module ends in `#print axioms` lines; its
main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

Labels as in `HIGHD_GAMES.md`: BRIDGE (a classical result, re-proved in Lean in the exact model
stated) / PROVED / PROVED-WEAKER / CONDITIONAL / DEFINITION / ILLUSTRATION / NAMED PREMISE /
THESIS. Lemmas marked "Auxiliary step" in the source are PROVED intermediate steps and are not
listed here.

## 1. The connections model (`Signalling.Games.Connections`)

Source: M. O. Jackson & A. Wolinsky, *A strategic model of social and economic networks*, J.
Econ. Theory 71 (1996), 44–74 [verify: proposition numbers].

Model: `n` individuals; a network is any simple graph on them (Mathlib's `SimpleGraph`). Each
link costs each end `c`; an individual gets `δ^d` from each individual at graph distance `d`
(Mathlib's `SimpleGraph.dist`), nothing from those it cannot reach; `0 < δ < 1`. The value of a
network is the sum of the payoffs. Results are for every network on `n ≥ 3` individuals.

| Declaration | Statement | Label |
|---|---|---|
| `u`, `value`, `Efficient`, `PairwiseStable`, `star` | Payoffs, total value, efficiency, pairwise stability, the star with a given centre. | DEFINITION |
| `R_le` | A graph with `k` edges has at most `k(k + 1)` ordered pairs of distinct connected vertices. | PROVED |
| `t_le` | A linked pair is worth `δ - c` to each end; an unlinked connected pair at most `δ²`. | PROVED |
| `value_top`, `value_star`, `value_bot` | The complete network is worth `n(n-1)(δ-c)`, the star `2(n-1)(δ-c) + (n-1)(n-2)δ²`, the empty network `0`. | PROVED |
| `value_le_max` | If `c ≥ δ - δ²`, every network is worth at most `max 0 (value of the star)`. | PROVED |
| `efficient_top_iff` | The complete network is efficient iff `c ≤ δ - δ²`. | BRIDGE |
| `top_unique_efficient` | If `c < δ - δ²`, every other network is worth strictly less than the complete one. | BRIDGE |
| `efficient_star_iff` | The star is efficient iff `δ - δ² ≤ c ≤ δ + (n-2)δ²/2`. | BRIDGE |
| `efficient_bot_iff` | The empty network is efficient iff `c ≥ δ + (n-2)δ²/2`. | BRIDGE |
| `pairwiseStable_iff_top` | If `c < δ - δ²`, the complete network is the only pairwise stable network. | BRIDGE |
| `u_star_center_cut` | Cutting a leaf changes the centre's payoff by exactly `c - δ`. | PROVED |
| `star_pairwiseStable_iff` | The star is pairwise stable iff `δ - δ² ≤ c ≤ δ`. | BRIDGE |
| `star_efficient_not_stable_iff` | The star is efficient and not pairwise stable iff `δ < c ≤ δ + (n-2)δ²/2`. | PROVED-WEAKER (star only) |

Scope: uniqueness of the efficient network is proved only in the low band; that every
efficient network in the middle band is a star, and that the empty network is the only
efficient one in the high band, are not formalised, so on `δ < c ≤ δ + (n-2)δ²/2` the divergence of efficiency and stability is proved
for the star, not for every efficient network. The complete list of pairwise stable networks
for `c ≥ δ - δ²` is not formalised. At the band edges the efficient network is not unique (ties),
which is why the bounds are non-strict.

## 2. Contagion of a convention (`Signalling.Games.Contagion`)

Source: S. Morris, *Contagion*, Rev. Econ. Stud. 67 (2000), 57–78.

Model: an individual adopts the new convention once at least a fraction `q` of its neighbours
have (`q` is the basin size of the old convention; `q < 1/2` iff the new one is risk
dominant). Adoption is cumulative (`lineStep`, `treeStep`), as in Morris's contagion operator [verify].
A finite seed spreads if every individual eventually adopts.

| Declaration | Statement | Label |
|---|---|---|
| `lineStep`, `LineSpreads`, `treeStep`, `TreeSpreads`, `Valid`, `nbrs` | The line `ℤ`; the `k`-regular tree as reduced words over `k` letters. | DEFINITION |
| `nbrs_card` | Every vertex of the tree model has exactly `k` neighbours. | PROVED |
| `line_contagion` | On the line some finite seed spreads iff `q ≤ 1/2`. | BRIDGE |
| `tree_contagion` | On the `k`-regular tree (`k ≥ 2`) some finite seed spreads iff `q ≤ 1/k` [verify: the source's value for the tree]. | BRIDGE |

Both proofs turn on one fact: far enough from the seed, an individual has at most one neighbour
nearer to it, so the seed can offer at most a fraction `1/degree`.

Relation to `Signalling.Games.LocalConventions`: there, on a cycle with simultaneous revision,
the risk-dominant convention (`q < 1/2`) spreads from two neighbours. `line_contagion` gives the
exact threshold on the line, with ties resolved towards adoption.

Scope: the equivalence with best-reply dynamics in which adopters may switch back is not
formalised [verify: Morris's lemma].

## 3. The key player: effort equals Katz–Bonacich centrality (`Signalling.Games.KeyPlayer`)

Source: C. Ballester, A. Calvó-Armengol & Y. Zenou, *Who's who in networks. Wanted: the key
player*, Econometrica 74 (2006), 1403–1417.

Model: payoff `uᵢ(x) = xᵢ - xᵢ²/2 + φ ∑ⱼ gᵢⱼ xᵢ xⱼ`, `G` any real matrix with zero diagonal,
efforts unrestricted reals, any number of individuals.

| Declaration | Statement | Label |
|---|---|---|
| `deviation_gap` | The best reply `1 + φ(Gx)ᵢ` beats any other effort `y` by `(y - best)²/2`. | PROVED |
| `isNash_iff` | `x` is a Nash equilibrium iff `(I - φG)x = 1`. | PROVED |
| `nash_eq_bonacich` | If `1` is not an eigenvalue of `φG` (implied by `|φ| ρ(G) < 1`; the implication is not formalised), the unique equilibrium is `(I - φG)⁻¹ 1`. | BRIDGE |
| `bonacich_series` | If `‖φG‖ < 1` in the max-row-sum norm, the equilibrium is `(∑ₖ (φG)ᵏ) 1`, the walk-count form. | PROVED-WEAKER |
| `line3_effort` | On the line of three, efforts are `(1+φ)/(1-2φ²)`, `(1+2φ)/(1-2φ²)`, `(1+φ)/(1-2φ²)`. | ILLUSTRATION |

`nash_eq_bonacich` uses a hypothesis weaker than the source's spectral-radius condition, so it
covers the source's case (the implication from `|φ| ρ(G) < 1` is standard but not formalised). The series form uses the row-sum norm, which bounds the spectral
radius but can exceed it; hence the weaker label there. The key-player result proper
(intercentrality) is not formalised.

## 4. Weak ties (`Signalling.Games.WeakTies`)

Sources: M. S. Granovetter, *The strength of weak ties*, Am. J. Sociol. 78 (1973), 1360–1380;
D. Easley & J. Kleinberg, *Networks, Crowds, and Markets* (2010), Chapter 3 [verify: chapter].

| Declaration | Statement | Label |
|---|---|---|
| `IsLocalBridge`, `StrongTriadicClosure` | An edge whose ends share no neighbour; two strong ties at one individual close into an edge. | DEFINITION |
| `bridge_no_triangle` | A bridge (Mathlib's `IsBridge`) lies in no triangle. | BRIDGE |
| `IsBridge.isLocalBridge` | Every bridge is a local bridge. | BRIDGE |
| `localBridge_weak` | Under strong triadic closure, if `u` has another strong tie, a local bridge at `u` is weak. | BRIDGE |
| `bridge_weak` | The same for bridges. | BRIDGE |

The hypothesis that `u` has a second strong tie is needed: an individual whose only tie is a
bridge can have that tie strong without violating triadic closure.
