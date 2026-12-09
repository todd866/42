# Epidemics: diseases, like codes, need a population to persist, in Lean 4

Stylised and classical models in [`lean/Anthro/Epidemics/`](../lean/Anthro/Epidemics/)
(aggregator `Anthro.Epidemics`). The modules cover the Kermack–McKendrick final size and
herd-immunity threshold, a stylised critical community size for an acute immunising infection,
group size under pathogen load, and caring for sick kin under infection risk. Each model is
stated with its assumptions. Interpretations are **THESIS** and are kept out of theorem
statements.

Related work: [`CULTURE.md`](CULTURE.md) (this branch is cut from `culture2`): the Tasmania
threshold, the ratchet and language thresholds, and writing as a store. Hamilton's rule is
reused from `Anthro.LifeHistory.Hamilton` ([`LIFE_HISTORY.md`](LIFE_HISTORY.md)).

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (23 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE.

---

## 1. Final size and herd immunity — `Anthro.Epidemics.FinalSize`

Kermack & McKendrick 1927, *A contribution to the mathematical theory of epidemics*, Proc. R.
Soc. Lond. A 115, 700–721 [verify].

Model: in the SIR model in a large closed population, started by a vanishingly small number
of infectives, the fraction `z` eventually infected satisfies `z = 1 − exp(−R₀ z)`. The
derivation from the SIR differential equations is not formalised; the relation is the stated
model. With a fraction `p` immune, the effective reproduction number is `R₀(1 − p)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| Final-size relation | The SIR final size satisfies `z = 1 − exp(−R₀ z)` (taken as the model, not derived here) | NAMED PREMISE | Kermack & McKendrick 1927 [verify] |
| `F`, `finalSize` | `F(R, z) = 1 − e^{−Rz} − z`; the unique positive root for `R₀ > 1`, else `0` | DEFINITION | — |
| `final_size_existsUnique` | For `R₀ > 1` there is exactly one positive root | BRIDGE | Kermack & McKendrick 1927 [verify] |
| `finalSize_mem` | For `R₀ > 1` the root lies in `(0, 1)` | BRIDGE | — |
| `finalSize_strictMono` | For `1 < R₁ < R₂`, the root rises strictly with `R₀` | BRIDGE | — |
| `finalSize_gt_herd` | For `R₀ > 1`, the root exceeds `1 − 1/R₀` (the epidemic overshoots the herd-immunity threshold) | BRIDGE | — |
| `finalSize_tendsto_one` | The root tends to `1` as `R₀ → ∞` | BRIDGE | — |
| `herd_immunity_iff` | For `R₀ > 0`: `R₀(1 − p) ≤ 1` iff `p ≥ 1 − 1/R₀` | BRIDGE | Anderson & May 1991, *Infectious Diseases of Humans* [verify] |

Proof route: uniqueness from the strict convexity of `exp` (a line meets `e^{−Rz}` in at most
two points, and `z = 0` is one of them); existence from the intermediate value theorem between
`(R₀ − 1)/(2R₀)`, where `F > 0` by `e^x > 1 + x`, and `1`, where `F < 0`. The helpers
`no_two_roots`, `pos_near_zero`, `root_above`, `finalSize_spec` and `finalSize_eq` carry
PROVED (helper).

## 2. Critical community size, stylised — `Anthro.Epidemics.CommunitySize`

Bartlett 1957, *Measles periodicity and community size*, J. R. Stat. Soc. A 120, 48–70
[verify]. The model is a stylised deterministic stand-in for Bartlett's stochastic analysis.

Model (DEFINITION): population `N > 0`, birth and death rate `μ > 0` per step, transmission
`β > 0`, recovery `γ > 0`, lifelong immunity:
`S′ = S + μN − βSI/N − μS`, `I′ = I + βSI/N − γI − μI`; `R₀ = β/(γ + μ)`; endemic
`S* = N/R₀`, `I* = μN(1 − 1/R₀)/(γ + μ)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `stepS`, `stepI`, `R0`, `Sstar`, `Istar`, `Ncrit` | The update, `R₀`, the endemic equilibrium and `N_c = (γ + μ)/(μ(1 − 1/R₀))` | DEFINITION | — |
| Fade-out criterion | The infection persists iff the endemic equilibrium carries at least one infective, `I* ≥ 1` | NAMED PREMISE | after Bartlett 1957 [verify] |
| `endemic_fixed` | For `N, μ, β, γ > 0`, `(S*, I*)` is a fixed point | PROVED | — |
| `endemic_pos_iff` | For `N, μ, β, γ > 0`: `I* > 0` iff `R₀ > 1` | PROVED | — |
| `persists_iff` | For `μ, γ > 0` and `R₀ > 1`: the infection persists iff `N ≥ N_c` | PROVED | — |
| `critical_antitone_birth` | At fixed `R₀ > 1` and `γ > 0`, `N_c` falls strictly as the birth rate rises | PROVED | — |

The model captures Bartlett's mechanism (births must replenish susceptibles) but not his
numbers: the real critical size for measles (a few hundred thousand) comes from stochastic
fade-out in the troughs between epidemics, which this deterministic criterion does not model.

THESIS (not proved): that "a population threshold for persistence" is one shape shared by
the Tasmania threshold `N* = exp(α/β − γ)` (`CULTURE.md` §1), the ratchet and language
thresholds `n* = log λ / log(1 − ρ)` (§2, §5), and the critical community size `N_c`: in each,
a code or a pathogen persists only when the population carrying it replaces losses faster than
they occur.

## 3. Group living and pathogen load — `Anthro.Epidemics.GroupSize`

Stylised; see Alexander 1974, *The evolution of social behavior*, Annu. Rev. Ecol. Syst. 5,
325–383 [verify], for the trade-off.

Model (DEFINITION): a member of a group of size `n > 0` gains `b(n)` from cooperation (`b`
concave) and pays `τ κ(n)` for infection, with `κ` the contact load (convex, increasing) and
`τ ≥ 0` transmissibility.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `piLog` | Exact case `B log n − τ k n` (contacts proportional to group size) | DEFINITION | — |
| `foc_is_max` | A payoff concave on `(0, ∞)` with zero derivative at `n* > 0` is maximised there | PROVED | — |
| `optimum_shrinks` | `b` concave and `κ` convex, both differentiable on `(0, ∞)`, `κ′ > 0`, `0 ≤ τ₁ < τ₂`: first-order conditions `b′(nᵢ) = τᵢ κ′(nᵢ)` give `n₂ < n₁` | PROVED | — |
| `log_linear_optimum` | For `B, τ, k > 0`, `n* = B/(τ k)` maximises `B log n − τ k n` over `(0, ∞)` | PROVED | — |
| `log_linear_strictAnti` | For `B, k, τ₁ > 0`, the exact optimum falls strictly as `τ` rises | PROVED | — |

## 4. Caring for sick kin — `Anthro.Epidemics.KinCare`

Model (DEFINITION): caring costs the carer `C` directly and infects the carer with probability
`q`, at fitness cost `D`; the relative gains `B`. In the regression form of Hamilton's rule
(`Anthro.LifeHistory.Hamilton`), the model reads the cost `−β₁` as `C + qD` and the benefit `β₂`
as `B`. These identifications are hypotheses.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `caring_spreads_iff` | Under Hamilton's assumptions (least-squares fit, frequency weights, positive mean fitness, varying genetic value, no transmission bias) and `−β₁ = C + qD`, `β₂ = B`: caring spreads iff `r B > C + qD` | CONDITIONAL | Hamilton 1964 [verify] |
| `threshold_relatedness` | For `B > 0`: `r B > C + qD` iff `r > (C + qD)/B` | ILLUSTRATION | — |
| `threshold_rises_with_risk` | For `B, D > 0`, the threshold relatedness rises strictly with `q` | PROVED | — |
| `care_stops_iff` | For `B, D > 0`, the threshold is below `1` (some relative can qualify) iff `q < (B − C)/D` | ILLUSTRATION | — |

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `FinalSize` | 11 | 2 |
| `CommunitySize` | 4 | 6 |
| `GroupSize` | 4 | 1 |
| `KinCare` | 4 | 0 |

Theorem counts include helper lemmas. Labels on the rows of this document: BRIDGE 6, PROVED 9,
CONDITIONAL 1, ILLUSTRATION 2, NAMED PREMISE 2, DEFINITION 3, plus one THESIS paragraph.
