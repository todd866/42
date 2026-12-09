# Behaviour: human behavioural ecology in Lean 4

Classical models from human behavioural ecology and cultural evolution, in
[`lean/Anthro/Behaviour/`](../lean/Anthro/Behaviour/) (aggregator `Anthro.Behaviour`). Each
is a stated model with its assumptions listed. **BRIDGE** marks a textbook result stated
faithfully and proved. Interpretations of human behaviour are **THESIS** and are kept out of
theorem statements.

Related work elsewhere: a general two-type Spence model and a Grafen-style handicap
condition are on the `cooperation` branch (`Signalling/Games/CostlySignals.lean`). A
`conform` recursion used for between-group variance is on the `culturalgroups` branch
(`Anthro/SocialStructure/CulturalGroupSelection.lean`). This module proves the
single-population fixed points, stability and basins, which that file does not.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms. Citations marked [verify] have not been checked against the
source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**.

---

## 1. Costly signalling of hunting skill — `Anthro.Behaviour.HuntingSignal`

Model (DEFINITION): a hunter of high (`H`) or low (`L`) skill chooses ordinary foraging or a
show-off strategy (large, widely shared game). Showing off costs a type-`θ` hunter `C θ`
relative to ordinary foraging, net of the food it returns. Being believed high-skill brings a
social benefit `B > 0`; being believed low-skill brings `0`. In the honest separating profile
show-off reveals `H`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `IsSeparating`, `IsReverseSeparating`, `SeparatesAt` | Incentive conditions for honest separation, reversed separation, and separation at signal intensity `s` | DEFINITION | Hawkes 1991, Ethol. Sociobiol. 12, 29–54 [verify]; Smith & Bliege Bird 2000, Evol. Hum. Behav. 21, 245–261 [verify] |
| `separating_iff` | The honest-separation inequalities hold iff `C_H ≤ B ≤ C_L` | PROVED | Smith & Bliege Bird 2000 [verify] |
| `separating_iff_of_free` | If `C_H = 0` and `0 ≤ B`, they hold iff `B ≤ C_L − C_H` | PROVED | — |
| `reverse_impossible` | With `C_H < C_L`, the incentive inequalities for the reversed profile never hold | PROVED | — |
| `single_crossing_iff` | `0 < B`, `0 < c_H`, `0 < c_L`, costs `c θ · s`: intensity `s` separates iff `B/c_L ≤ s ≤ B/c_H`; some separating intensity exists iff `c_H ≤ c_L` (the linear two-type incentive lemma) | PROVED | — |

"The cost difference exceeds the benefit" is the exact condition only
when showing off is free for the skilled (`separating_iff_of_free`). In general the exact
condition is `C_H ≤ B ≤ C_L`: the benefit must cover the skilled hunter's cost but not the
unskilled one's.

THESIS (not proved): the showing-off reading of men's big-game hunting. Big game is shared
widely, so the hunter's household gains little food from it, yet hunting it displays skill
that others reward. The model says when such a display can be honest. It does not say that
any society's big-game hunting is maintained this way rather than by provisioning.

---

## 2. Risk-sensitive foraging — `Anthro.Behaviour.RiskSensitive`

Model (DEFINITION): a forager must gather at least `R`. The safe option returns `m`; the
variable option returns `m ± d` with probability `1/2` each (`d > 0`). The forager maximises
the probability of meeting `R`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `pSafe`, `pVar`, `pLS` | Success probabilities: safe, two-point variable, location–scale `m + σZ` | DEFINITION | Stephens 1981, Anim. Behav. 29, 628–629 [verify] |
| `variable_better_iff` | The variable option is strictly better iff `m < R ≤ m + d` | BRIDGE | Stephens 1981 [verify]; Stephens & Krebs 1986, ch. 6 [verify] |
| `safe_better_iff` | The safe option is strictly better iff `m − d < R ≤ m` | BRIDGE | Stephens 1981 [verify] |
| `tie_iff` | They tie iff `R ≤ m − d` or `m + d < R` | PROVED | — |
| `locationScale_rule` | For strictly increasing `F`, the upper-tail value `1 − F((R − m)/σ)` (the success probability when `F` is a continuous distribution function) strictly rises with `σ` if `m < R` and strictly falls if `m > R` | BRIDGE | Stephens & Krebs 1986 [verify] |

| Premise | Statement | Label |
|---|---|---|
| Normal case | The standard normal distribution function `Φ` is continuous and strictly increasing; with it, `locationScale_rule` gives the rule for normally distributed returns | NAMED PREMISE |

The normal case holds only under that premise; it is not proved here.

THESIS (not proved): a household facing a shortfall before the lean season should take long
shots (a risky hunt, an unreliable plot), and one that already has enough should play safe.
This is the energy-budget rule as applied to subsistence decisions by Winterhalder, Lu &
Tucker (1999, J. Archaeol. Res. 7, 301–348 [verify]).

---

## 3. Embodied capital — `Anthro.Behaviour.EmbodiedCapital`

Model (DEFINITION): juvenile investment `x ≥ 0` costs `x` and raises adult productivity by
`g x` per adult period (`g 0 = 0`). `L` adult periods discounted by `δ` give the weight
`A = ∑_{t=1}^{L} δ^t`. Net value: `A g x − x`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `adultWeight`, `net`, `IsOptimal` | `∑ δ^t`; `A g x − x`; maximiser over `x ≥ 0` | DEFINITION | Kaplan et al. 2000, Evol. Anthropol. 9, 156–185 [verify] |
| `invest_pays_iff` | Investment `x` beats none iff the discounted adult gain exceeds the juvenile cost, `A g x > x` | PROVED | Kaplan et al. 2000 [verify] |
| `adultWeight_strictMono` | `A` strictly increases with adult lifespan (`δ > 0`) | PROVED | — |
| `investment_monotone` | `g` strictly increasing, `A₁ < A₂`, optima `x₁`, `x₂`: `x₁ ≤ x₂` (no concavity needed) | BRIDGE | Kaplan et al. 2000 [verify]; Kaplan & Robson 2002, PNAS 99, 10221–10226 [verify] |
| `lifespan_raises_investment` | If `g` is strictly increasing and optima exist, `L₁ < L₂` gives `x₁ ≤ x₂`: a longer adult lifespan never lowers optimal juvenile investment | BRIDGE | Kaplan et al. 2000 [verify] |
| `investment_strict` | With `g` strictly increasing, at an interior optimum where `g` is differentiable with `g' ≠ 0`, a strictly larger weight gives strictly more investment | PROVED | — |

Existence of an optimum is not proved; the comparative statics apply wherever optima exist.

THESIS (not proved): the coevolution of skill-intensive foraging, long juvenile dependence and
long adult life in humans. Each raises the return to the others. The theorem proves one
direction of that loop: longer life raises investment.

---

## 4. Conformist transmission — `Anthro.Behaviour.Conformist`

Model (DEFINITION): a large population with share `p` holding trait `A`; conformist
transmission with strength `D`: `p' = p + D p (1 − p)(2p − 1)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `conform`, `orbit` | The recursion and its iterates | DEFINITION | Boyd & Richerson 1985, *Culture and the Evolutionary Process*, ch. 7 [verify] |
| `conform_fixed_iff` | For `D ≠ 0` the fixed points are exactly `0`, `1/2`, `1` | BRIDGE | Boyd & Richerson 1985 [verify] |
| `conform_hasDerivAt` | Slope of the recursion: `1 + D(−6p² + 6p − 1)` | PROVED | — |
| `conform_deriv` | Slope `1 − D` at `0` and `1` (absolute value below one for `0 < D ≤ 1`), slope `1 + D/2 > 1` at `1/2` | BRIDGE | Boyd & Richerson 1985 [verify] |
| `conform_tendsto_one` | `0 < D ≤ 1`: every start in `(1/2, 1]` gives a non-decreasing orbit converging to `1` | BRIDGE | Boyd & Richerson 1985 [verify] |
| `conform_tendsto_zero` | `0 < D ≤ 1`: every start in `[0, 1/2)` converges to `0` | BRIDGE | Boyd & Richerson 1985 [verify] |
| `conform_repels_half` | `D > 0`: one step moves any `p ∈ (0, 1)`, `p ≠ 1/2`, strictly further from `1/2` | PROVED | — |

The basin results are stronger than local stability: the basin of `1` is all of `(1/2, 1]`
and of `0` all of `[0, 1/2)`. The restriction `D ≤ 1` keeps the orbit in `[0, 1]`.

THESIS (not proved): conformist learning keeps neighbouring human groups culturally distinct.
Each group is pulled to whichever variant is locally common, so between-group differences in
custom can persist despite contact.

---

## Declaration count

| Module | Theorems/lemmas | Definitions |
|---|---:|---:|
| `HuntingSignal` | 4 | 3 |
| `RiskSensitive` | 4 | 3 |
| `EmbodiedCapital` | 5 | 3 |
| `Conformist` | 9 | 2 |

Labels on the rows of this document: BRIDGE 9, PROVED 10, DEFINITION 4, NAMED PREMISE 1, plus four THESIS
statements in prose. Helper lemmas not listed: `conform_symm`, `orbit_symm`, `conform_upper`.
