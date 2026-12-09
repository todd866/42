# Cities: settlement and scale

Lean: `lean/Anthro/Cities/` (aggregator `Anthro.Cities`). Stylised models of city sizes, urban
scaling and residential sorting. Persons move, settle and interact; no city or group acts as a
unitary agent. Readings about real cities are THESIS.

Sources:

- X. Gabaix (1999), "Zipf's law for cities: an explanation", *Quarterly Journal of Economics*
  114(3):739–767, doi 10.1162/003355399556133.
- H. Kesten (1973), "Random difference equations and renewal theory for products of random
  matrices", *Acta Mathematica* 131:207–248, doi 10.1007/BF02392040.
- L. M. A. Bettencourt, J. Lobo, D. Helbing, C. Kühnert and G. B. West (2007), "Growth,
  innovation, scaling, and the pace of life in cities", *PNAS* 104(17):7301–7306,
  doi 10.1073/pnas.0610172104.
- L. M. A. Bettencourt (2013), "The origins of scaling in cities", *Science* 340(6139):1438–1441,
  doi 10.1126/science.1235823.
- T. C. Schelling (1971), "Dynamic models of segregation", *Journal of Mathematical Sociology*
  1(2):143–186, doi 10.1080/0022250X.1971.9989794.
- B. Malinowski (1922), *Argonauts of the Western Pacific*, London: Routledge.

## 1. Zipf's law from random growth (`Zipf.lean`)

Normalised city sizes are multiplied each period by independent growth factors `γ`, with the same
distribution for every city whatever its size (Gibrat's law), above a reflecting barrier. `γ`
takes finitely many values `γ i > 0` with probabilities `p i`. Above the barrier the tail
`G(s) = P(size > s)` of a stationary distribution satisfies `G(s) = ∑ p i · G(s/γ i)`.

| Declaration | Statement | Label |
|---|---|---|
| (premise) | Above the barrier the tail of a stationary distribution satisfies `G(s) = ∑ p i · G(s/γ i)` | NAMED PREMISE |
| (premise) | Under the barrier a stationary distribution exists and its tail is a power law `C·s^(-ζ)` far above the barrier (Kesten 1973; Gabaix 1999) | NAMED PREMISE |
| (premise) | Normalising by the total makes the mean growth factor `∑ p i · γ i = 1` | NAMED PREMISE |
| `moment` | `∑ p i · γ i ^ ζ` | DEFINITION |
| `pareto_stationary_iff` | A Pareto tail `C·s^(-ζ)` solves the stationarity equation iff `∑ p i · γ i ^ ζ = 1` | PROVED (cf. Gabaix 1999) |
| `bernoulli_ge`, `bernoulli_le` | Bernoulli's inequality for real exponents, `ζ > 1` and `0 < ζ < 1` | BRIDGE (Bernoulli) |
| `zipf_exponent_unique` | Mean growth `1` and non-degenerate growth: for `ζ > 0`, `∑ p i · γ i ^ ζ = 1` iff `ζ = 1` | PROVED (cf. Gabaix 1999) |
| `zipf` | Mean growth `1` and non-degenerate growth: for `ζ > 0`, a Pareto tail `C·s^(-ζ)` solves the stationarity equation iff `ζ = 1` | PROVED (cf. Gabaix 1999) |
| `witness` | Growth `1/2` or `3/2` with equal chance meets every hypothesis of `zipf_exponent_unique` | ILLUSTRATION |
| `no_barrier_spreads` | Without a barrier, the variance of log size grows without bound (restates `log_wealth_variance_unbounded` from `Anthro/Commons/MultiplicativeLuck.lean`) | PROVED |
| (reading) | The rank–size regularity of real city systems comes from proportional growth | THESIS |

The existence of the stationary distribution and the power-law form of its tail (the
Kesten-type part) are named premises, not proved, and no theorem here takes them as hypotheses.
What is proved is the one-step statement: a Pareto tail solves the stationarity equation exactly
when its exponent is `1`. Zipf's law for a stationary distribution follows only together with
those premises.

## 2. Urban scaling (`Scaling.lean`)

A city of `N` residents has density `ρ = k·N^d` (the case usually quoted is `d = 1/3`). Each exponent comes
from one stated assumption:

- (A1) each resident interacts with everyone within a fixed area of land;
- (A2) each resident needs network length equal to the spacing between residents, `ρ^(-1/2)`;
- (A3) each resident interacts with everyone within a fixed area of the network they use (fixed
  width `w`).

| Declaration | Statement | Label |
|---|---|---|
| `density`, `landInteractions`, `networkLength`, `networkInteractions` | The model quantities under (A1)–(A3) | DEFINITION |
| `land_interactions` | (A1): total interactions `a·k·N^(1+d)` | DEFINITION (unfolded) |
| `land_interactions_third` | (A1), `d = 1/3`: total interactions `a·k·N^(4/3)` | DEFINITION (unfolded) |
| `network_length` | (A2): network length `k^(-1/2)·N^(1-d/2)` | DEFINITION (unfolded) |
| `network_length_third` | (A2), `d = 1/3`: `N^(5/6)` | DEFINITION (unfolded; cf. Bettencourt 2013) |
| `network_per_capita_anti` | For `d > 0`, network length per resident falls strictly with size: sublinear infrastructure | PROVED |
| `network_interactions` | (A2)+(A3): total interactions `(a/w)·k^(1/2)·N^(1+d/2)` | DEFINITION (unfolded) |
| `network_interactions_third` | (A2)+(A3), `d = 1/3`: `N^(7/6)` | DEFINITION (unfolded; cf. Bettencourt 2013) |
| (reading) | Larger cities produce more per resident because residents meet more people | THESIS |

Divergence: under the stated model (interaction over a fixed land area, density `N^(1/3)`), total
interactions scale as `N^(4/3)`. The exponent `7/6` needs interaction along the infrastructure
network (A3), whose area scales as `N^(5/6)`.

## 3. Schelling segregation (`Schelling.lean`)

`n` homes on a ring (`ZMod n`), two types. Each person looks at their two neighbours and wants to
move if `same < 2θ`. Stable: nobody wants to move.

| Declaration | Statement | Label |
|---|---|---|
| `same`, `Stable` | Same-type neighbours; no one wants to move | DEFINITION |
| `stable_mild_iff` | For `0 < θ ≤ 1/2` (content when half one's neighbours are of the other type): stable iff nobody is surrounded by the other type | PROVED |
| `mild_block_two` | Then every block has at least two members | PROVED-WEAKER |
| `const_of_succ` | If each person matches the next, everyone matches person `0` | PROVED |
| `stable_strict_iff` | For `1/2 < θ ≤ 1`: stable iff everyone is of one type, so the ring is a single block | PROVED |
| `strict_mixed_unstable` | For `1/2 < θ ≤ 1`, with both types present someone wants to move | PROVED |
| `twoBlocks`, `witness` | Four homes in two blocks of two: stable at `θ = 1/2`, not at `θ = 3/4` | ILLUSTRATION |
| `sameW`, `StableW` | Same-type sites at offsets `1..w` on either side (`2w` distinct neighbours when `2w < n`; on a smaller ring sites are counted with multiplicity); stability at radius `w` | DEFINITION |
| `ind_pair`, `shift_le` | Counting lemmas: a home matches at most one of two different types; shifting an indicator sum that starts at `1` does not increase it | PROVED |
| `boundary_bound` | Two adjacent persons of different types have at most `2w` same-type neighbours between them | PROVED |
| `stableW_strict_iff` | At any radius `w ≥ 1`, for `1/2 < θ ≤ 1`: stable iff the ring is a single block | PROVED |
| (reading) | Mild individual preferences produce marked residential sorting | THESIS |

Divergence: with `θ > 1/2` nobody accepts being in a local minority, so the clause "even when
each person would accept being a minority" cannot hold together with `θ > 1/2`. For `θ > 1/2`
the result is stronger than a block-size bound: at every radius the only stable configurations
are single blocks (`stableW_strict_iff`). For `0 < θ ≤ 1/2` the preferences are tie-accepting, not
minority-accepting: at radius 1 every such `θ` is the same test, at least half the neighbours of
the same type, which still rejects being surrounded. For that range only the radius-1 bound,
blocks of at least two, is proved; Schelling's finding that mild preferences under
moving dynamics produce large blocks is not proved.

## 4. The kula ring is forced (`KulaCycle.lean`)

Completes `Anthro/Gifts/Kula.lean`, where "must pass on" and no accumulation gave only a bijection
(`no_accumulation_iff_bijective`, `twoPairs_counterexample`).

| Declaration | Statement | Label |
|---|---|---|
| `period_eq_card` | A bijection on `n` partners under which every valuable reaches everyone returns each valuable after exactly `n` steps and not before: a single `n`-cycle | BRIDGE (cyclic permutations) |
| `ring_relabelling` | Then a relabelling of the partners by `ZMod n` turns the rule into the necklace step `Kula.necklace k 1 = k + 1` | PROVED |

## Where this runs counter to the program's ontology

- **Growth as independent random shocks.** Gabaix's derivation treats each city's growth as an
  independent draw from one size-independent distribution (Gibrat's law). The persons who move,
  found firms and build are not independent draws: their decisions are coupled across cities and
  over time. The model's fluctuation is a stand-in for that coupled activity, not a description
  of it. What it gets right: given the named premises (a stationary distribution with a
  power-law tail), the exponent can only be `1`; `zipf` proves that exponent step. And without
  a barrier log size spreads without bound (`no_barrier_spreads`).
- **Flat pairwise counting.** (A1) and (A3) count contacts as flat pairs in a homogeneous
  population: every resident meets everyone within a fixed area, each contact counted once and
  weighted alike. Who meets whom in a city is structured by household, work, kin and
  institution at several levels, and hierarchical structure changes how totals scale with
  size. The exponents here are exponents of the flat model.
- **One exponent for a whole system.** Zipf's law and the urban scaling exponents (`5/6`,
  `7/6`) are flat power laws fitted to a cross-section of cities. A single exponent is a
  low-dimensional summary of a high-dimensional process, and the fits are fragile.
  J. Eeckhout (2004), "Gibrat's law for (all) cities", *American Economic Review*
  94(5):1429–1451, doi 10.1257/0002828043052303, finds that the full size distribution is close to lognormal, with the
  Pareto tail a feature of the largest cities only. E. Arcaute et al. (2015), "Constructing
  cities, deconstructing scaling laws", *Journal of the Royal Society Interface*
  12(102):20140745, doi 10.1098/rsif.2014.0745, find that the exponents move with how city boundaries are drawn.
  C. R. Shalizi (2011), "Scaling and hierarchy in urban economies", arXiv:1102.4101, and
  J. C. Leitão, J. M. Miotto, M. Gerlach and E. G. Altmann (2016), "Is this scaling
  nonlinear?", *Royal Society Open Science* 3(7):150649, doi 10.1098/rsos.150649, find that
  power-law scaling is often not distinguishable from other functional forms. None of
  these is formalised here; the Lean proves only what the exponents are under the stated
  assumptions (A1)–(A3), not that real cities follow them.
- **Clocked moves and a single threshold.** Schelling's model has persons moving in discrete
  steps under one fixed preference threshold; this module stylises it further to a ring and
  proves nothing about the moves themselves, only which configurations are stable. What it gets right, and what the Lean confirms: with
  `θ > 1/2` the only stable configurations are single blocks at every radius
  (`stableW_strict_iff`), so local preferences alone fix the global pattern.

## Label counts

Counted by table row: PROVED 13 · PROVED-WEAKER 1 · BRIDGE 2 · NAMED PREMISE 3 · DEFINITION 10 ·
ILLUSTRATION 2 · THESIS 3

The scaling exponents are labelled DEFINITION because each is the model's definitions unfolded
with exponent arithmetic; the content is in the assumptions (A1)–(A3), not in the proofs.
