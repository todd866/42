# Mating: search, selection on mating success, runaway and assortment, in Lean 4

Classical models in [`lean/Anthro/Mating/`](../lean/Anthro/Mating/) (aggregator
`Anthro.Mating`). The modules cover sequential mate search as an optimal-stopping problem, the
Bateman gradient and its variance decomposition, a linearised Fisherian runaway, and the
inflation of additive variance by assortative mating. All four are applied to human societies
only. Each model is stated with its assumptions. Interpretations are **THESIS** and are kept
out of theorem statements.

Related work: [`EPIDEMICS.md`](EPIDEMICS.md), [`CULTURE.md`](CULTURE.md) and
[`LIFE_HISTORY.md`](LIFE_HISTORY.md). Nothing here imports those modules.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (35 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE.

---

## 1. Mate search as optimal stopping — `Anthro.Mating.Secretary`

Lindley 1961, *Dynamic programming and decision theory*, Applied Statistics 10, 39–51
[verify]; Ferguson 1989, *Who solved the secretary problem?*, Statistical Science 4, 282–296
[verify]; Todd & Miller 1999, *From pride and prejudice to persuasion: satisficing in mate
search*, in *Simple Heuristics That Make Us Smart* [verify].

Model (DEFINITION): `n ≥ 2` candidates are met one at a time in uniformly random order; each
can be ranked against those already met; a refused candidate cannot be recalled; the searcher
wants the best. The rule "pass over the first `m ≥ 1`, then take the first candidate better
than all before" succeeds with probability `P(m) = (m/n) · T(m)`, where
`T(m) = ∑_{j=m}^{n−1} 1/j`, and `P(0) = 1/n`. With `r = m + 1` this is
`P(r) = ((r − 1)/n) · ∑_{k=r}^{n} 1/(k − 1)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| Success formula | The rule succeeds with probability `P(m)` above, over uniformly random orders: derived in `Anthro.Rearing.SecretaryDerived` (`succProb_eq` for `1 ≤ m`, `succProb_zero` for `m = 0`; see [`REARING.md`](REARING.md)) | BRIDGE | Lindley 1961 [verify] |
| `T`, `P`, `mstar` | The tail sum, the success probability, and `m*`: the least `m ≥ 1` with `T(m + 1) ≤ 1` | DEFINITION | — |
| `P_succ_sub` | For `1 ≤ m < n`: `P(m + 1) − P(m) = (T(m + 1) − 1)/n` | PROVED | — |
| `mstar_isMax` | For `n ≥ 2` and every `m ≤ n − 1`: `P(m) ≤ P(m*)` | BRIDGE | Lindley 1961 [verify] |
| `tail_ge_log` | For `1 ≤ m ≤ n`: `log n − log m ≤ T(m)` | PROVED | — |
| `tail_le_log` | For `2 ≤ m ≤ n`: `T(m) ≤ log(n − 1) − log(m − 1)` | PROVED | — |
| `mstar_bounds` | For `n ≥ 2`: `n/e − 1 ≤ m* < (n − 1)/e + 1` | PROVED (helper) | — |
| `mstar_div_tendsto` | `m*/n → 1/e` as `n → ∞` | BRIDGE | Lindley 1961 [verify] |
| `rstar_div_tendsto` | `r*/n → 1/e` with `r* = m* + 1` | BRIDGE | — |
| `Pstar_tendsto` | The optimal success probability `P(m*)` tends to `1/e` | BRIDGE | Lindley 1961 [verify] |
| `accept_scales` | For `a > 0`: `a · P(m) ≤ a · P(m*)` | ILLUSTRATION | — |

Two-sided search. The reading of `accept_scales` is unformalised: if the chosen candidate accepts
with probability `a`, independently of rank, and a refusal ends the search, then success is
`a · P(m)` and `m*` is still optimal. Only the scaled inequality is proved.
When candidates also choose, a refused searcher continues, the chance of acceptance depends on
how the candidate ranks the searcher, and each candidate runs a stopping rule of their own.
The problem becomes a game between searchers on both sides, and its equilibria depend on the
joint distribution of the two rankings. That game is not formalised here, and the `1/e` results
above make no claim about it.

## 2. Bateman gradients — `Anthro.Mating.Bateman`

Bateman 1948, *Intra-sexual selection in …* [title abridged], Heredity 2, 349–368 [verify];
Arnold 1994, *Bateman's principles and the measurement of sexual selection in …* [title
abridged], American Naturalist 144, S126–S149.

Model (DEFINITION): a finite set of people of one sex. Person `i` has mating success `x i`
(number of mates) and reproductive success `y i` (offspring summed over mates). With
deviations from the mean `dx`, `dy`, `Sxx = ∑ dx²` and `Sxy = ∑ dx·dy`, the Bateman gradient
is the least-squares slope `β = Sxy/Sxx` and the residual is `e = dy − β·dx`. The selection
gradient on mating success is the same slope computed on relative fitness `y/ȳ`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `mean`, `dev`, `S`, `grad`, `resid`, `RS`, `MS`, `selGrad` | Mean, deviation, sums of products, gradient, residual, reproductive success as a sum over mates, mating success as the number of mates, selection gradient | DEFINITION | — |
| `var_decomp` | If `Sxx ≠ 0`: `Syy = β²·Sxx + ∑ e²` and `∑ dx·e = 0`, exactly, in any finite population | BRIDGE | standard least-squares variance decomposition |
| `var_decomp_mean` | The same identity divided by the population size (variance form) | PROVED | — |
| `dev_mul` | Scaling a variable scales its deviations | PROVED (helper) | — |
| `constant_fecundity` | If every mating yields `c` offspring and mating success varies, `β = c` and every residual is `0` | PROVED | — |
| `selGrad_eq` | The selection gradient on mating success equals `β/ȳ` | PROVED | — |
| `steeper_stronger` | Two sexes with equal total offspring (each child has one parent in each), equal numbers and positive total offspring: the sex with the steeper Bateman gradient has the strictly larger selection gradient on mating success. The gradients are slopes only where mating success varies (`Sxx ≠ 0`) in each sex; otherwise `grad` is `0` by Lean's division convention and the comparison carries no biological content | BRIDGE | Arnold 1994 |

## 3. Fisherian runaway, linearised — `Anthro.Mating.Runaway`

Fisher 1930, *The Genetical Theory of Natural Selection*; Lande 1981, *Models of speciation by
sexual selection on polygenic traits*, PNAS 78, 3721–3725 [verify]; Kirkpatrick 1982, *Sexual
selection and the evolution of female choice*, Evolution 36, 1–12 [verify].

Model (DEFINITION): `z` is the mean of a display trait in one sex and `p` the mean preference
for it in the other. Net selection on the trait is `s = a·p − c·z`, with sexual selection of
strength `a > 0` and natural selection of strength `c` toward the optimum `0`. The trait
responds with additive variance `G > 0`; the preference has no direct selection and responds
only through the genetic covariance `B`. One generation: `z′ = z + G·s`, `p′ = p + B·s`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `sel`, `step`, `traj` | Net selection, one generation, `t` generations | DEFINITION | — |
| `equilibrium_iff` | For `a, G > 0`: a state is fixed iff `p = (c/a)·z` (the line of equilibria) | BRIDGE | Lande 1981 [verify] |
| `s_step` | `s′ = (1 + aB − cG)·s` | PROVED | — |
| `s_iter` | `s_t = (1 + aB − cG)^t · s_0` | PROVED | — |
| `trajectory_line` | Every trajectory moves on a straight line of slope `B/G`: `B(z_t − z_0) = G(p_t − p_0)` | PROVED | — |
| `ratio_iff` | For `a, G > 0`: `c/a < B/G` iff `aB − cG > 0` | PROVED (helper) | — |
| `runaway_iff` | For `a, G > 0`, `B ≥ 0`, `cG < 2` and `s_0 ≠ 0`: `abs(s_t) → ∞` iff `B/G > c/a`, the slope of the trajectories exceeds the slope of the line of equilibria | BRIDGE | Lande 1981 [verify] |
| `approach_iff` | Same conditions: `s_t → 0` iff `B/G < c/a` | BRIDGE | Lande 1981 [verify] |
| `neutral_at_boundary` | If `aB = cG`, `s_t = s_0` for every `t` | PROVED | — |
| `runaway_traits` | For `a, c ≥ 0`: if `abs(s_t) → ∞` then `a·abs(p_t) + c·abs(z_t) → ∞` | PROVED | — |

The conditions `B ≥ 0` and `cG < 2` keep the discrete-time map from overshooting the line of
equilibria (they give `1 + aB − cG > −1`); in Lande's continuous-time model they are not needed.
Within the linear model the boundary `B/G = c/a` is exact: above it the distance from the line
grows geometrically, below it it shrinks, and on it it is constant.

## 4. Assortative mating and additive variance — `Anthro.Mating.Assortative`

Fisher 1918, *The correlation between relatives on the supposition of Mendelian inheritance*,
Transactions of the Royal Society of Edinburgh 52, 399–433; Crow & Felsenstein 1968, *The
effect of assortative mating on the genetic composition of a population*, Eugenics Quarterly
15, 85–97 [verify]; Bulmer 1980, *The Mathematical Theory of Quantitative Genetics*.

Model (DEFINITION, infinitesimal model): partners correlate with coefficient `ρ` in phenotype
on a trait with heritability `h²`, so their breeding values correlate with coefficient `h²ρ`.
A child's breeding value is the parental midpoint plus a segregation term of fixed variance
`V₀/2`, where `V₀` is the additive variance under random mating. The additive variance obeys
`V′ = (1 + h²ρ)/2 · V + V₀/2`. Here `h²` is held fixed at its stationary value; in the full
model it moves with `V`, which changes the transient.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `step`, `traj`, `Vstar` | The recursion, `t` generations, and `V* = V₀/(1 − h²ρ)` | DEFINITION | — |
| `stationary_eq` | For `h²ρ ≠ 1`: `V` is a fixed point iff `V = V₀/(1 − h²ρ)` | BRIDGE | Fisher 1918; Crow & Felsenstein 1968 [verify] |
| `iter_eq` | For `h²ρ ≠ 1`: `V_t − V* = ((1 + h²ρ)/2)^t · (V_0 − V*)` | PROVED | — |
| `tendsto_stationary` | For `−1 < h²ρ < 1`: `V_t → V*` from any start | PROVED | — |
| `inflates_iff` | For `0 < h² ≤ 1`, `V₀ > 0` and `ρ < 1`: `V* > V₀` iff `ρ > 0` | PROVED | — |
| `deflates_iff` | Same conditions: `V* < V₀` iff `ρ < 0` (disassortative mating) | PROVED | — |

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `Secretary` | 15 | 3 |
| `Bateman` | 6 | 8 |
| `Runaway` | 9 | 3 |
| `Assortative` | 5 | 3 |

Theorem counts include helper lemmas (the Secretary helpers `T_eq`, `T_anti`, `T_nonneg`,
`T_one_ge`, `exists_stop` and `mstar_spec` are not tabled). Labels on the rows of this
document: BRIDGE 11, PROVED 15, PROVED (helper) 3, ILLUSTRATION 1,
DEFINITION 4.
