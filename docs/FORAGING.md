# Foraging: human behavioural ecology in Lean 4

Classical models from the behavioural ecology of hunter-gatherer foraging, in
[`lean/Anthro/Foraging/`](../lean/Anthro/Foraging/) (aggregator `Anthro.Foraging`). Each is a
stated model with its assumptions listed. These are **BRIDGE** results: textbook theorems
stated faithfully and proved. Interpretations of human behaviour are **THESIS** and are kept
out of theorem statements.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms. Citations marked [verify] have not been checked against the
source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**.

---

## 1. Prey choice (diet breadth) — `Anthro.Foraging.PreyChoice`

Model (DEFINITION): while searching, a forager meets resource type `i` at rate `λ i > 0`.
Taking an item yields energy `e i` and costs handling time `h i > 0`; its profitability is
`e i / h i`. A diet `S` (or partial preferences `p i ∈ [0, 1]`) has long-run return rate
`R = ∑ λ e / (1 + ∑ λ h)` (Holling's disc equation). Search and handling are exclusive, and
encounters are sequential with known values.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `gain`, `time`, `rate`, `rateP` | `∑ λ e`, `1 + ∑ λ h`, their ratio; the partial-preference rate | DEFINITION | MacArthur & Pianka 1966, Am. Nat. 100, 603–609 [verify]; Charnov 1976, Am. Nat. 110, 141–151 [verify] |
| `include_iff` | Adding type `k ∉ S` strictly raises the rate iff `e k / h k > R(S)`. With `S` the better-ranked types, this is the inclusion rule | BRIDGE | Charnov 1976 [verify]; Stephens & Krebs 1986, *Foraging Theory*, ch. 2 [verify] |
| `include_le_iff` | Weak form: adding `k` does not lower the rate iff `e k / h k ≥ R(S)` | PROVED | — |
| `include_indep_encounter` | Whether `k` should be added does not depend on `λ k`: any two positive values give the same answer | PROVED | Stephens & Krebs 1986 [verify] |
| `optimal_diet_ranked` | In a rate-maximising diet, every included type is at least as profitable as every excluded type | BRIDGE | Stephens & Krebs 1986 [verify] |
| `optimal_diet_threshold` | At an optimal diet `S`: every included type has profitability at least `R(S)`, every excluded type at most `R(S)` | BRIDGE | Charnov 1976 [verify]; Stephens & Krebs 1986 [verify] |
| `exists_optimal_diet` | With finitely many types an optimal diet exists (so the two results above are not vacuous) | PROVED | — |
| `zero_one_rule` | At a rate-maximising `p ∈ [0,1]^ι`, each type has `p k = 0` or `p k = 1`, unless its profitability exactly equals the optimal rate | BRIDGE | Stephens & Krebs 1986 [verify] |

The proof of the zero-one rule uses only that the rate is a linear-fractional function of each
`p k`, so it is monotone in `p k` with the sign of `e k D − h k N`. The tie case cannot be
removed: there the rate is constant in `p k`. Existence of a maximising partial-preference
vector (a compactness argument) is not formalised; `exists_optimal_diet` covers whole diets.

THESIS (not proved): when the encounter rate with high-ranked game falls (depletion, a
drought, a larger camp), the rate of the diet of better types falls, so lower-ranked
resources such as seeds and small game enter the diet. This is the standard reading of
broad-spectrum shifts in the archaeological record, and also why a rarely met resource can
be ignored however abundant the ones below it.

---

## 2. The marginal value theorem — `Anthro.Foraging.MarginalValue`

Model (DEFINITION): a forager travels for `τ > 0` between patches and stays `T ≥ 0` in each,
gaining `g T`. The long-run rate is `g T / (T + τ)`. `IsOptimalStay g τ T*` means `T* ≥ 0`
maximises this over `T ≥ 0`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `rate`, `IsOptimalStay` | `g T / (T + τ)`; maximiser over `T ≥ 0` | DEFINITION | Charnov 1976, Theor. Popul. Biol. 9, 129–136 [verify] |
| `mvt_first_order` | At an interior optimal stay where `g` is differentiable, `g'(T*) = g T* / (T* + τ)` | BRIDGE | Charnov 1976 [verify] |
| `mvt_sufficient` | If `g` is concave on `[0, ∞)` and `g'(T*) = g T*/(T* + τ)`, then `T*` is optimal | BRIDGE | Charnov 1976 [verify] |
| `mvt_exists` | `g` continuous on `[0, ∞)`, bounded above, positive somewhere: an optimal stay exists | PROVED | — |
| `optimalStay_pos` | If also `g 0 ≤ 0`, every optimal stay is interior | PROVED | — |
| `mvt_exists_marginal` | Adding differentiability on `(0, ∞)` and `g 0 ≤ 0`: some interior optimal stay exists and it satisfies `g'(T*) = g T*/(T* + τ)` | BRIDGE | Charnov 1976 [verify] |
| `mvt_travel_monotone` | `τ₁ < τ₂` and optimal stays with positive gains: `T₁ ≤ T₂` | PROVED | Charnov 1976 [verify]; Stephens & Krebs 1986 [verify] |
| `mvt_travel_strict` | If moreover `T₁ > 0` and `g` is differentiable at `T₁`: `T₁ < T₂` | PROVED | — |

The comparative statics need no concavity and no uniqueness: they follow from comparing the
two optimality inequalities (a revealed-preference argument). Concavity is used only for
sufficiency of the first-order condition.

THESIS (not proved): foragers who must walk further between patches (sparser resources, a
camp further from them) should stay longer and deplete each patch further. Central-place
load size rising with distance is a close relative, not formalised here.

---

## 3. Food sharing — `Anthro.Foraging.FoodSharing`

### Tolerated theft

Model (DEFINITION): a holder has `X > 0` units of a divisible food, keeps `x` and a claimant
would get `X − x`. The holder values its keep at `V x`, the claimant its portion at `W y`; both
are concave (diminishing marginal value). Defending a kept unit costs the holder `k > 0` times
the claimant's value of that unit: the claimant presses harder for units it values more, and
`k` turns that pressure into the holder's cost. The holder's net payoff is
`V x − k (W X − W (X − x))`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `holderNet` | `V x − k (W X − W (X − x))` | DEFINITION | Blurton Jones 1984, *A selfish origin for human food sharing: tolerated theft*, Ethol. Sociobiol. 5, 1–3 [verify]; Winterhalder 1996, *A marginal model of tolerated theft*, Ethol. Sociobiol. 17, 37–53 [verify] |
| `theft_optimal` | `V`, `W` concave, `k ≥ 0`. If at `x*` the holder's marginal value equals the claimant's cost-adjusted marginal value, `V'(x*) = k W'(X − x*)`, keeping `x*` is optimal: every further unit is worth less to the holder than it costs to defend | BRIDGE | Blurton Jones 1984 [verify]; Winterhalder 1996 [verify] |
| `theft_first_order` | At an interior optimal keep in `(0, X)`, `V'(x*) = k W'(X − x*)` | BRIDGE | Winterhalder 1996 [verify] |
| `log_split` | `V = a log`, `W = b log`: the holder keeps exactly `a X/(a + k b)`, optimal over `(0, X)` | ILLUSTRATION | — |
| `asymmetric_defend_iff` | Same values, `0 < x < X`: the holder's marginal value `a/x` is at least the claimant's adjusted marginal value `k b/(X − x)` iff `x ≤ a X/(a + k b)` | PROVED | — |
| `asymmetric_undefended_share` | The share not worth defending is `k b X/(a + k b)` | PROVED | — |
| `net` | Special case of a claimant with constant marginal value `c`: `V x − c x` | DEFINITION | — |
| `theft_optimal_of_marginal` | Constant claimant value: `V'(x*) = c` makes `x*` optimal | PROVED | — |
| `windfall_shared` | Constant claimant value: `x*` is optimal over `[0, X]` for every `X ≥ x*`, so the undefended share `X − x*` rises one-for-one with `X` | PROVED | — |
| `log_keep_exact` | Constant claimant value, `V = a log`: the holder keeps exactly `a / c` | ILLUSTRATION | — |

The keep's independence of `X` in `windfall_shared` is an artefact of the constant claimant
value. When the claimant's marginal value also diminishes, the keep grows with `X` (in the
logarithmic case, in proportion to it). Not modelled: who becomes the claimant, several
claimants at once, and the claimant's own cost of pressing.

### Risk pooling

Model (DEFINITION): `n` foragers have returns `X i` (random variables on a probability space,
square-integrable where variance is used) and split the total equally.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `pooled` | `(1/n) ∑ X i` | DEFINITION | Winterhalder 1986, J. Anthropol. Archaeol. 5, 369–392 [verify] |
| `pooled_mean` | If every return has mean `m`, so does the pooled share | BRIDGE | Winterhalder 1986 [verify] |
| `pooled_variance` | Pairwise independent returns with common variance `σ²`: the pooled share has variance `σ²/n` | BRIDGE | Winterhalder 1986 [verify]; Kaplan & Hill 1985, *Food sharing among Ache foragers*, Curr. Anthropol. 26, 223–246 [verify] |
| `pooled_variance_lt` | With `n ≥ 2` and `σ² > 0`, `σ²/n < σ²` | PROVED | — |
| `pooled_utility_pointwise` | Concave `u`: `u(pooled) ≥ (1/n) ∑ u(X i)` at every outcome | PROVED | Jensen's inequality |
| `pooled_utility_ge` | Concave `u`, integrable utilities: expected utility of the pooled share is at least the average expected utility alone | BRIDGE | Jensen's inequality; Winterhalder 1986 [verify] |
| `pooled_utility_ge_common` | If each forager alone has expected utility `EU`, pooling gives at least `EU` | PROVED | — |

Independence is used only for the variance result; the mean and utility results hold for any
joint distribution. Not modelled: free riding, reciprocity enforcement, and correlated
returns (which reduce the variance gain).

THESIS (not proved): large game, which arrives in big, unpredictable packages, is the food
most widely shared among hunter-gatherers. Both accounts predict this: a big package lowers the
holder's marginal value far below that of claimants who have none, and its returns are the
most variable. They differ on who gains: under
tolerated theft the holder loses by sharing and shares only because defence costs more;
under pooling every participant gains in expected utility.

---

## 4. The ideal free distribution — `Anthro.Foraging.IdealFree`

Model (DEFINITION): patches `i` renew resources at rates `Q i > 0`; `N > 0` people spread over
them, `n i > 0` in patch `i`, `∑ n = N` (treated as continuous). Each person in patch `i`
takes in `Q i / n i`. People know the intakes and move freely.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `intake`, `inputMatching` | `Q i / n i`; `n i = N Q i / ∑ Q` | DEFINITION | Fretwell & Lucas 1970, Acta Biotheor. 19, 16–36 [verify]; Parker 1978 [verify] |
| `inputMatching_sum` | Input matching allocates exactly `N` people | PROVED | — |
| `inputMatching_equal_intake` | Under input matching everyone's intake is `∑ Q / N` | BRIDGE | Fretwell & Lucas 1970 [verify] |
| `equal_intake_unique` | Any allocation over all patches with equal intakes is input matching, with intake `∑ Q / N` | BRIDGE | Fretwell & Lucas 1970 [verify] |
| `no_gain_from_moving` | At input matching, `δ > 0` people moving into any patch get less than the common intake | PROVED | — |

Not modelled: unoccupied patches with other intake functions (Allee effects, interference),
travel costs, and unequal competitive ability.

THESIS (not proved): in the settlement of new land, the richest habitats are occupied first
and poorer ones as density lowers returns in the rich ones (Kennett, Anderson & Winterhalder
2006, *The ideal free distribution, food production, and the colonization of Oceania*
[verify]). Departures from equal intake are evidence of barriers to free movement, such as
territorial defence or social restriction.

---

## Declaration count

| Module | Theorems/lemmas | Definitions |
|---|---:|---:|
| `PreyChoice` | 10 | 4 |
| `MarginalValue` | 7 | 2 |
| `FoodSharing` | 15 | 3 |
| `IdealFree` | 5 | 2 |

Labels on the rows of this document: BRIDGE 14, PROVED 16, ILLUSTRATION 2, DEFINITION 6.
Four THESIS statements are in prose. Helper lemmas not listed in the tables: `time_pos`,
`rate_insert_le_of`, `sum_update` (`PreyChoice`), `tangent_le` (`FoodSharing`), `sum_Q_pos`
(`IdealFree`).
