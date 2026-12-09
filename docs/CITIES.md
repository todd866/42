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
| (premise) | Under the barrier a stationary distribution exists and its tail is a power law `C·s^(-ζ)` far above the barrier (Kesten 1973; Gabaix 1999) | NAMED PREMISE |
| (premise) | Normalising by the total makes the mean growth factor `∑ p i · γ i = 1` | NAMED PREMISE |
| `moment` | `∑ p i · γ i ^ ζ` | DEFINITION |
| `pareto_stationary_iff` | A Pareto tail `C·s^(-ζ)` solves the stationarity equation iff `∑ p i · γ i ^ ζ = 1` | BRIDGE (Gabaix 1999) |
| `bernoulli_ge`, `bernoulli_le` | Bernoulli's inequality for real exponents, `ζ > 1` and `0 < ζ < 1` | BRIDGE (Bernoulli) |
| `zipf_exponent_unique` | Mean growth `1` and non-degenerate growth: for `ζ > 0`, `∑ p i · γ i ^ ζ = 1` iff `ζ = 1` | BRIDGE (Gabaix 1999) |
| `zipf` | Hence the only stationary Pareto tail has exponent exactly `1`, and `C/s` is stationary | CONDITIONAL |
| `witness` | Growth `1/2` or `3/2` with equal chance: mean `1`, non-degenerate | ILLUSTRATION |
| `no_barrier_spreads` | Without a barrier, the variance of log size grows without bound (restates `log_wealth_variance_unbounded` from `Anthro/Commons/MultiplicativeLuck.lean`) | BRIDGE (Commons) |
| (reading) | The rank–size regularity of real city systems comes from proportional growth | THESIS |

The existence of the stationary distribution and the power-law form of its tail (the
Kesten-type part) are premises, not proved. What is proved is that, given them, the exponent must
be `1`.

## 2. Urban scaling (`Scaling.lean`)

A city of `N` residents has density `ρ = k·N^d` (requested case `d = 1/3`). Each exponent comes
from one stated assumption:

- (A1) each resident interacts with everyone within a fixed area of land;
- (A2) each resident needs network length equal to the spacing between residents, `ρ^(-1/2)`;
- (A3) each resident interacts with everyone within a fixed area of the network they use (fixed
  width `w`).

| Declaration | Statement | Label |
|---|---|---|
| `density`, `landInteractions`, `networkLength`, `networkInteractions` | The model quantities under (A1)–(A3) | DEFINITION |
| `land_interactions` | (A1): total interactions `a·k·N^(1+d)` | PROVED |
| `land_interactions_third` | (A1), `d = 1/3`: `N^(4/3)`, not the requested `N^(7/6)` | PROVED-WEAKER |
| `network_length` | (A2): network length `k^(-1/2)·N^(1-d/2)` | PROVED |
| `network_length_third` | (A2), `d = 1/3`: `N^(5/6)` | BRIDGE (Bettencourt 2013) |
| `network_per_capita_anti` | For `d > 0`, network length per resident falls strictly with size: sublinear infrastructure | PROVED |
| `network_interactions` | (A2)+(A3): total interactions `(a/w)·k^(1/2)·N^(1+d/2)` | PROVED |
| `network_interactions_third` | (A2)+(A3), `d = 1/3`: `N^(7/6)` | BRIDGE (Bettencourt 2013) |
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
| `same_le_two` | At most two same-type neighbours | PROVED |
| `stable_mild_iff` | For `0 < θ ≤ 1/2` (content when half one's neighbours are of the other type): stable iff nobody is surrounded by the other type | PROVED |
| `mild_block_two` | Then every block has at least two members | PROVED-WEAKER |
| `const_of_succ` | If each person matches the next, everyone matches person `0` | PROVED |
| `stable_strict_iff` | For `1/2 < θ ≤ 1`: stable iff everyone is of one type, so the ring is a single block | PROVED |
| `strict_mixed_unstable` | For `1/2 < θ ≤ 1`, with both types present someone wants to move | PROVED |
| `twoBlocks`, `witness` | Four homes in two blocks of two: stable at `θ = 1/2`, not at `θ = 3/4` | ILLUSTRATION |
| (reading) | Mild individual preferences produce marked residential sorting | THESIS |

Divergence: only neighbourhoods of radius 1 are treated. With `θ > 1/2` this forces a single
block (stronger than a size bound). With mild preferences the exact bound is blocks of at least
two; Schelling's result that mild preferences under moving dynamics produce large blocks, and wider
neighbourhoods, are not proved.

## 4. The kula ring is forced (`KulaCycle.lean`)

Completes `Anthro/Gifts/Kula.lean`, where "must pass on" and no accumulation gave only a bijection
(`no_accumulation_iff_bijective`, `twoPairs_counterexample`).

| Declaration | Statement | Label |
|---|---|---|
| `period_eq_card` | A bijection on `n` partners under which every valuable reaches everyone returns each valuable after exactly `n` steps and not before: a single `n`-cycle | BRIDGE (cyclic permutations) |
| `ring_relabelling` | Then a relabelling of the partners by `ZMod n` turns the rule into the ring step `k ↦ k + 1` | PROVED |

## Label counts

Counted by table row: PROVED 10 · PROVED-WEAKER 2 · BRIDGE 7 · CONDITIONAL 1 · NAMED PREMISE 2 ·
DEFINITION 3 · ILLUSTRATION 2 · THESIS 3
