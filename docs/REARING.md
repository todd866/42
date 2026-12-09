# Rearing: helpers, maturity and weaning, in Lean 4

Models in [`lean/Anthro/Rearing/`](../lean/Anthro/Rearing/) (aggregator `Anthro.Rearing`). The
modules derive the secretary success probability from uniformly random orders, treat
cooperative breeding and pooled care, give a stylised version of the invariance of age at
maturity times adult mortality, and model weaning age under food sharing by others. All are
applied to human societies only. Each model is stated with its assumptions. Interpretations
are **THESIS** and are kept out of theorem statements.

Related work: [`MATING.md`](MATING.md) (the secretary formula, whose derivation is §1 here),
[`LIFE_HISTORY.md`](LIFE_HISTORY.md) (Hamilton's rule, reused in §2) and
[`DEMOGRAPHY.md`](DEMOGRAPHY.md) (the time-budget model, reused in §2, with its scope).

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (40 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE.

---

## 1. The secretary formula from random orders — `Anthro.Rearing.SecretaryDerived`

Lindley 1961, *Dynamic programming and decision theory*, Applied Statistics 10, 39–51
[verify]; Ferguson 1989, *Who solved the secretary problem?*, Statistical Science 4, 282–296
[verify].

Model (DEFINITION): `n + 1` candidates at positions `0, …, n` have distinct ranks `0, …, n`, the
best being rank `n`. An order of arrival is a permutation `σ` from positions to ranks; all
`(n + 1)!` orders are equally likely, so a probability is a count divided by `(n + 1)!`. A
*record* is a candidate who beats everyone before. The rule with cutoff `m` passes over the
first `m` and takes the first later record; it succeeds when that record is the best.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Record`, `Success`, `succProb`, `E`, `B` | Record; success of the rule; success probability (count over `(n + 1)!`); orders with the best at `k`; those orders with the best of positions before `k` at `j` | DEFINITION | — |
| `success_iff` | For `m ≥ 1`: the rule succeeds iff the best is at a position `k ≥ m` and the best of positions `0, …, k − 1` is among the first `m` | PROVED | — |
| `card_E` | The best is at a given position in exactly `n!` orders | PROVED | — |
| `card_B` | For `j < k`: `k · card (B k j) = n!`, so given the best at `k`, the best-before-`k` is at each earlier position with probability `1/k` | PROVED | — |
| `mem_B_swap`, `card_B_eq`, `card_E_eq` | Swapping two positions is the symmetry that makes those places equally likely | PROVED (helper) | — |
| `succProb_eq` | For `1 ≤ m ≤ n`: the success probability is `P(m) = (m/(n + 1)) · ∑_{k=m}^{n} 1/k`, the formula of `Anthro.Mating.Secretary` | BRIDGE | Lindley 1961 [verify] |
| `succProb_zero` | With cutoff `0` the rule takes the first candidate and succeeds with probability `1/(n + 1)`, matching `P(0)` | PROVED | — |
| `succProb_optimal` | For `n ≥ 1` and every cutoff `m ≤ n`: the derived success probability at `m` is at most that at `m*` (the cutoff of `Anthro.Mating.Secretary`) | BRIDGE | Lindley 1961 [verify] |

With `r = m + 1` and `k` counted from 1 this is the textbook statement: the best is at place
`k ≥ r` with probability `1/(n + 1)`, and is then chosen iff the best of the first `k − 1` lies
in the first `r − 1` places, which has probability `(r − 1)/(k − 1)`. The success formula
used in [`MATING.md`](MATING.md) is derived here.

## 2. Cooperative breeding and pooled care — `Anthro.Rearing.Alloparenting`

Hrdy 2009, *Mothers and Others: The Evolutionary Origins of Mutual Understanding*, Harvard
University Press [verify]; Hamilton 1964, *The genetical evolution of social behaviour. I*,
Journal of Theoretical Biology 7, 1–16 [verify]; Hawkes, O'Connell, Blurton Jones, Alvarez &
Charnov 1998, *Grandmothering, menopause, and the evolution of human life histories*, PNAS 95,
1336–1339 [verify].

Model (DEFINITION). *Helping*: a helper forgoes own reproduction `C` to raise a breeder's output
by `B`; relatedness to the breeder's offspring is `r`. In the regression form of Hamilton's rule
(`Anthro.LifeHistory.Hamilton`) the model reads helping as `−β₁ = C`, `β₂ = B`; these are
hypotheses. *Pooled care*: a dependent child needs care time `τ > 0` per period for `D > 0`
periods; the mother has `Tm` per period and each of `k` helpers gives `Th ≥ 0`. In a steady
state the number of dependents is the birth rate times `D`, so a birth rate `b` is feasible iff
`b · D · τ ≤ Tm + k·Th`.

**Scope.** The care budget reuses `Anthro.Demography.TimeBudget` and inherits its scope
(see [`DEMOGRAPHY.md`](DEMOGRAPHY.md) §3): one uniform cost per unit of care, care time
interchangeable among carers, no economies of scale or coordination cost. The time-budget model
is a flat, code-free structure; real pooled care is organised by codes (who cares for whom, and
when) that it omits, so the exact gains below are the gains of interchangeable time, not of any
particular household.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `helping_spreads_iff` | Under Hamilton's assumptions (least-squares fit, frequency weights, positive mean fitness, varying genetic value, no transmission bias) and `−β₁ = C`, `β₂ = B`: helping spreads iff `r B > C` | CONDITIONAL | Hamilton 1964 [verify] |
| `threshold_relatedness` | For `B > 0`: `r B > C` iff `r > C/B` | ILLUSTRATION | — |
| Steady state | The number of dependents equals the birth rate times the length of dependence `D` (assumed, not derived) | NAMED PREMISE | — |
| `pooled`, `bmax`, `interval` | `Tm + k·Th`; `capacity (Tm + k·Th) τ / D = (Tm + k·Th)/(τ D)`; `τ D/(Tm + k·Th)` | DEFINITION | — |
| `pooled_capacity` | Care capacity of mother and `k` helpers is the mother's plus `k` times one helper's (instance of `capacity_linear`) | ILLUSTRATION | — |
| `rate_feasible_iff` | For `τ, D > 0`: `b` is feasible iff `b ≤ bmax k` | PROVED | — |
| `bmax_isGreatest` | For `τ, D > 0`: `bmax k` is the highest feasible birth rate | PROVED | — |
| `bmax_eq` | `bmax k = bmax 0 + k · (Th/τ)/D`: each helper raises the highest birth rate by exactly one helper's care capacity over the length of dependence (from `pooled_capacity`) | PROVED | — |
| `interval_eq` | The shortest interbirth interval `τ D/(Tm + k·Th)` is `1/bmax k` | ILLUSTRATION | — |
| `interval_shortening` | For `Tm > 0`, `Th ≥ 0`: `k` helpers shorten it by exactly `τ D k Th / (Tm (Tm + k Th))` | ILLUSTRATION | — |
| `dependents_feasible_iff` | For `Tm, Th ≥ 0`, `τ > 0`: `N` dependents can be cared for at once iff `N ≤ ⌊(Tm + k·Th)/τ⌋` (instance of `groom_feasible_iff`) | ILLUSTRATION | — |

THESIS (not proved): that pooled care is what lets human mothers bear children faster than
one mother's time alone allows (Hrdy's cooperative-breeding argument). The theorems say only
what interchangeable care time buys in this budget.

## 3. Age at maturity times adult mortality, stylised — `Anthro.Rearing.Charnov`

Charnov 1993, *Life History Invariants: Some Explorations of Symmetry in Evolutionary
Ecology*, Oxford University Press [verify]; Charnov 1991, *Evolution of life history variation
among …* [title abridged], PNAS 88, 1134–1137 [verify] (its growth law only); Walker et al. 2006,
*Growth rates and life histories in twenty-two small-scale societies*, American Journal of
Human Biology 18, 295–311 [verify].

Model (DEFINITION): a person is born at size `W₀ = a⁴` (`a ≥ 0`) and grows by
`dW/dt = A·W^{3/4}` until maturity at age `α`, so `W(t) = (a + A t/4)^4`; then reproduces at
rate `A·W(α)^{3/4}`. Mortality is `M > 0` at every age, so survival to maturity is `e^{−Mα}`
and expected adult life `1/M`. Lifetime reproduction is `R₀(α) = e^{−Mα} · A·W(α)^{3/4}/M`.
More generally `F(α) = K · α^b · e^{−Mα}`. Populations that differ in adult mortality `M` are
compared at their optimal `α`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `F`, `W`, `R0` | `K α^b e^{−Mα}`; `(a + A t/4)^4`; `e^{−Mα} A W(α)^{3/4}/M` | DEFINITION | — |
| `log_ineq`, `F_eq_exp`, `W_rpow` | Log-fitness inequality; exponential form; `W^{3/4} = (a + A t/4)^3` | PROVED (helper) | — |
| `F_le` | For `K, b, M, α > 0`: `F(α) ≤ F(b/M)` | PROVED | — |
| `F_lt` | Strict unless `α = b/M` | PROVED | — |
| `alphaM_invariant` | For `K, b, M > 0`: any maximiser `α > 0` of `F` over positive ages satisfies `α · M = b`, for every `K` and `M` | PROVED | — |
| `growth_hasDerivAt` | For `A > 0`, `a ≥ 0`, `t ≥ 0`: `W` solves `dW/dt = A·W^{3/4}` | PROVED | — |
| `R0_eq` | For `A, α > 0`, `a ≥ 0`: `R₀(α) = e^{4aM/A} · F(α + 4a/A)` with `K = A⁴/(64 M)`, `b = 3` | PROVED | — |
| `charnov_alphaM_general` | For `A, M, α > 0`, `a ≥ 0`, and an optimum at a positive age (`4a/A < 3/M`): a maximiser of `R₀` satisfies `α · M = 3 (1 − δ^{1/4})`, with `δ = W(0)/W(α)` the size at birth relative to adult size | PROVED | — |
| `charnov_alphaM` | From zero size at birth (`a = 0`): `α · M = 3` | PROVED | — |

**Which case is proved.** One mortality rate at every age, the `3/4` growth law, and no
offspring-size trade-off or density dependence. Under these assumptions `α · M` is the same
in every population with the same relative birth size `δ`, whatever its mortality `M` and
growth constant `A`. The rows are labelled PROVED rather than BRIDGE because the published
model's assumptions (in particular on mortality before maturity) have not been checked
against this one [verify].

## 4. Weaning age and the interbirth interval — `Anthro.Rearing.Weaning`

Sellen 2007, *Evolution of infant and young child feeding: implications for contemporary
public health*, Annual Review of Nutrition 27, 123–148 [verify]; Kaplan, Hill, Lancaster &
Hurtado 2000, *A theory of human life history evolution: diet, intelligence, and longevity*,
Evolutionary Anthropology 9, 156–185 [verify]; Hawkes et al. 1998 (above).

Model (DEFINITION): a mother nurses one child at a time. Weaning at `w ≥ 0` frees her to
conceive and the next birth follows after a fixed `c > 0`, so the interbirth interval is
`w + c`. A weaned child survives with probability `(w + f)/(w + f + h)`, rising with the
provisioning received in units of nursing time, with half-saturation `h > 0`. Food sharing by
others, `0 ≤ f < c`, adds to the child's provisioning in the same units. The mother's rate of
producing surviving children is `R(w) = (w + f)/((w + f + h)(w + c))`. This is a
provisioning-time model rather than an energy budget: food from others substitutes one for one
for nursing time by assumption, and the length of childhood after weaning is not modelled.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `R`, `wstar`, `Rstar` | The rate; the critical point `w* = √h·√(c − f) − f`; the upper bound `R* = 1/(√h + √(c − f))²` | DEFINITION | — |
| `key` | `(w + f)(√h + √(c − f))² = (w + f + h)(w + c) − (w + f − √h·√(c − f))²` | PROVED (helper) | — |
| `R_le` | For `0 ≤ f < c`, `h > 0`, `w ≥ 0`: `R(w) ≤ 1/(√h + √(c − f))²` | PROVED | — |
| `R_lt` | Same conditions and `w ≠ w*`: strictly below | PROVED | — |
| `R_wstar` | For `f < c`, `h > 0`: `R(w*)` equals the bound | PROVED | — |
| `wstar_nonneg_iff` | For `0 ≤ f < c`, `h > 0`: `w* ≥ 0` iff `f² ≤ h (c − f)` (otherwise the optimum is a corner, not formalised) | PROVED | — |
| `wstar_strictAnti` | For `f₁ < f₂`: `w*(f₂) < w*(f₁)`. A fact about the expression `w*`; it is the optimal weaning age only when `w* ≥ 0` | PROVED | — |
| `interval_strictAnti` | `w* + c` falls likewise (the optimal interbirth interval only when `w* ≥ 0`) | PROVED | — |
| `Rstar_strictMono` | For `h > 0`, `f₁ < f₂ < c`: the upper bound `R*` rises with food sharing; it is the maximum on `w ≥ 0` only when `w* ≥ 0` | PROVED | — |
| `optimum_falls` | For `0 ≤ f₁ < f₂ < c`, `h > 0`, `f₂² ≤ h (c − f₂)`: both `w*` are feasible and maximise `R` on `w ≥ 0`; the optimal weaning age and interbirth interval are strictly lower at `f₂`, and the best attainable rate strictly higher | PROVED | — |

THESIS (not proved): that food from others is how human mothers combine early weaning with a
long childhood: children are weaned young because others feed them, and remain dependent
long after weaning because that feeding continues. The model shows only the first half, and only in the interior case
(`f² ≤ h (c − f)`, `optimum_falls`): more food from others lowers the optimal weaning age and
the interbirth interval. When food sharing is large enough that `w* < 0`, the optimum is to
wean at once, and that corner is not formalised. Childhood length
after weaning is not modelled.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `SecretaryDerived` | 13 | 5 |
| `Alloparenting` | 9 | 3 |
| `Charnov` | 10 | 3 |
| `Weaning` | 9 | 3 |

Theorem counts include helper lemmas (`E_eq_biUnion`, `B_disjoint`, `mul_swap_swap` and
`sum_fin_filter` are not tabled). Labels on the rows of this document: BRIDGE 2, PROVED 22,
PROVED (helper) 3, CONDITIONAL 1, ILLUSTRATION 5, NAMED PREMISE 1, DEFINITION 4, plus two
THESIS paragraphs.
