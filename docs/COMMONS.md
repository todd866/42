# Commons, institutions and the dispersion of wealth in Lean 4

Lean library: [`lean/Anthro/Commons/`](../lean/Anthro/Commons/), aggregator
[`lean/Anthro/Commons.lean`](../lean/Anthro/Commons.lean). Namespaces
`Unification.Anthro.Commons` (tragedy of the commons), `…Commons.Ostrom`,
`…Commons.MultiplicativeLuck` and `…Commons.Gini`. Build with
`cd lean && lake build Anthro.Commons`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Individuals act throughout: the users of a commons, the people who
monitor and sanction them, the people whose wealth is pooled. No firm or other organisation is
an agent.

## Status legend

* **PROVED**: the Lean statement is the claim in the row, and the statement is new here.
* **BRIDGE**: a classical result re-proved here, with its source.
* **PROVED-WEAKER**: a Lean theorem proves part of the claim; the row says what is missing.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.

Model hypotheses that appear as theorem arguments are part of the statement, not hidden premises.

---

## 1. Tragedy of the commons (`Tragedy.lean`)

H. S. Gordon (1954), "The economic theory of a common-property resource: the fishery", *Journal of
Political Economy* 62(2):124–142, doi 10.1086/257497; G. Hardin (1968), "The tragedy of the
commons", *Science* 162(3859):1243–1248, doi 10.1126/science.162.3859.1243.

The `n`-user Nash comparison `nash_total_exceeds_optimum` below is a finite-`n` game-theoretic
version of Gordon's open-access argument, not Gordon's own statement, so it is labelled PROVED;
`rent_dissipation` is the row that matches the open-access limit.

`n` users; user `i` puts in effort `e i`, total `E`. Total yield `E·A(E)` (`A` = average product),
shared in proportion to effort; effort costs `c` per unit. Rent = `E·(A(E) - c)`.

| Claim | Declaration | Status |
|---|---|---|
| A user's payoff `x·(A(x + others) - c)`; rent `E·(A(E) - c)` | `payoff`, `rent` | DEFINITION |
| **Concave yield**: if `A` is differentiable, `A' < 0` at `n·e`, the marginal product `A + E·A'` is nonincreasing, `n ≥ 2`, the symmetric profile `e > 0` is a Nash equilibrium over efforts `x ≥ 0`, and `E*` maximises rent, then `E* < n·e` | `nash_total_exceeds_optimum` | PROVED |
| Linear average product `A(E) = a - b·E`: payoff and rent in terms of `K = a - c` | `linPayoff`, `linRent` | DEFINITION |
| These agree with the general payoff and rent (unpacking the definitions) | `linPayoff_eq` | DEFINITION |
| With `K > 0`, `b > 0`: effort `K/((n+1)b) > 0` each is a symmetric Nash equilibrium of the game with efforts `x ≥ 0` | `linear_nash` | BRIDGE |
| With `K > 0`, `b > 0`: it is the only symmetric Nash equilibrium with effort `e ≥ 0` against deviations `x ≥ 0` | `linear_nash_unique` | BRIDGE |
| Rent is zero at total effort `K/b` | `open_access_zero_rent` | DEFINITION |
| Rent is maximised, uniquely, at `K/(2b)`, half the open-access level | `linear_optimum` | BRIDGE |
| Nash total effort is `n/(n+1)` of the open-access level | `linear_nash_total` | BRIDGE |
| Nash total exceeds the optimum iff `n ≥ 2` (`K, b > 0`) | `linear_overuse` | BRIDGE |
| Rent at Nash is `4n/(n+1)²` of the maximal rent | `linear_rent_ratio` | BRIDGE |
| **Full rent dissipation**: Nash rent `→ 0` as `n → ∞` | `rent_dissipation` | BRIDGE |
| In the linear model (`a > c`, `b > 0`, `n ≥ 2`), `(a−c)/(2b) < n·(a−c)/((n+1)b)`, proved by applying `nash_total_exceeds_optimum`, whose hypotheses are discharged inside the proof | `linear_witness` | ILLUSTRATION |
| Nash total effort `→` the open-access level as `n → ∞` | `nash_total_tendsto_open_access` | BRIDGE |

## 2. Monitoring and sanctions (`Ostrom.lean`)

E. Ostrom (1990), *Governing the Commons: The Evolution of Institutions for Collective Action*,
Cambridge University Press, doi 10.1017/cbo9780511807763. Stylised monitored quota game on the
linear model of section 1 (`K, b > 0`, `n ≥ 2`). Quota `q* = K/(2bn)` (the rent-maximising
share). A violator is detected with probability `μ`, a rule-keeper wrongly flagged with
probability `ε` (monitoring error); detection brings sanction `s`.

| Claim | Declaration | Status |
|---|---|---|
| Quota `K/(2bn)`; best over-harvest `x̂ = q* + K(n-1)/(4bn)`; largest gain `G = K²(n-1)²/(16bn²)` | `quota`, `bestDeviation`, `maxGain` | DEFINITION |
| With the others at the quota, harvesting `x` gains exactly `G - b·(x - x̂)²` over keeping it | `deviation_gain_eq` | PROVED |
| `G > 0` iff `n ≥ 2`; `x̂ > q*` | `maxGain_pos_iff`, `quota_lt_bestDeviation` | PROVED |
| Expected payoff under monitoring (sanction probability `ε` within quota, `μ` above it) | `monitoredPayoff` | DEFINITION |
| **Keeping to the quota is a Nash equilibrium iff `G ≤ (μ - ε)·s`**; with no monitoring errors, iff `μ·s ≥ G` | `quota_compliance_iff` | PROVED |
| **Minimal sanction**: with `ε < μ`, compliance is an equilibrium iff `s ≥ G/(μ - ε)` | `minimal_sanction` | PROVED |
| A sanction is workable if it deters (`G ≤ (μ-ε)s`) and rule-keepers' expected cost `ε·s` is at most their benefit `B` from the managed commons (participation constraint) | `Workable` | DEFINITION |
| A workable sanction exists iff `ε·G ≤ (μ - ε)·B` (`0 ≤ ε < μ`) | `regime_exists_iff` | PROVED |
| Whenever any sanction is workable, the least deterring one `G/(μ-ε)` is | `minimal_sanction_suffices` | PROVED |
| Participation: a rule-keeper stays in the managed commons only if the expected (wrongful) sanction `ε·s` is at most the benefit `B` | built into `Workable` | NAMED PREMISE |
| **Exactly which sanctions work** (`0 < ε < μ`): `s` is workable iff `G/(μ-ε) ≤ s ≤ B/ε`; a maximal sanction above `B/ε` drives rule-keepers out however well it deters | `workable_iff` | PROVED |
| In the quota game: workable for `G = maxGain` iff keeping to the quota is a Nash equilibrium and `ε·s ≤ B` | `workable_game_iff` | PROVED |
| Graduated sanctions in Ostrom's sense (escalating with repeat offences) do better than a flat sanction of equal deterrent power | — | THESIS |
| Ostrom's design principles explain which historical commons lasted | — | THESIS (empirical; not addressed) |

What is proved about "graduated beats maximal": with monitoring errors, the workable sanctions
form the interval `[G/(μ-ε), B/ε]`; the smallest deterring sanction is workable whenever any is,
and a sanction above `B/ε` is not. Escalation
across offences is not modelled.

## 3. Inequality from multiplicative luck (`MultiplicativeLuck.lean`)

J.-P. Bouchaud and M. Mézard (2000), "Wealth condensation in a simple model of economy",
*Physica A* 282(3–4):536–545, doi 10.1016/s0378-4371(00)00205-3. The pooling rule here is a
discrete-time version chosen for this library, not their model.

| Claim | Declaration | Status |
|---|---|---|
| **Without sharing**: with `w₀ > 0`, positive factors whose logs are in `L²`, pairwise independent and of equal variance `σ²`, `Var(log w_t) = t·σ²` exactly | `log_wealth_variance` | BRIDGE (variance of a sum of independent variables) |
| For `σ² > 0`, `Var(log w_t) → ∞` | `log_wealth_variance_unbounded` | BRIDGE |
| Population mean and variance on `N` people | `popMean`, `popVar` | DEFINITION |
| Squared deviations are smallest about the mean | `sum_sq_dev_le` | BRIDGE |
| Values in `[m, M]` have population variance at most `(M-m)²/4` | `popVar_le` | BRIDGE (Popoviciu's inequality, 1935 [verify]) |
| Pooling step `w' i = (1-τ)·R i·w i + τ·(∑ R j·w j)/N`; shares; wealth over time | `poolStep`, `share`, `pooledOrbit` | DEFINITION |
| Pooling conserves total wealth | `poolStep_sum` | PROVED |
| **Share bounds**: with `0 < τ ≤ 1`, positive factors and wealth, every share after a period lies in `[τ/N, 1 - τ + τ/N]` | `pooled_shares_bounds` | PROVED |
| Wealth stays positive | `pooledOrbit_pos` | PROVED |
| **Pooling bounds dispersion**: for every sequence of positive factors, at every time `t ≥ 1`, the population variance of log shares is at most `(log(N/τ))²/4` | `pooled_log_share_variance_bounded` | PROVED |
| Subtracting a constant leaves population variance unchanged | `popVar_sub_const` | BRIDGE |
| The population variance of log wealth obeys the same bound | `pooled_log_wealth_variance_bounded` | PROVED |
| Without pooling (`τ = 0`), two people with factors `1` and `r > 1`: population variance of log wealth is `(t·log r)²/4 → ∞` | `no_pooling_example` | ILLUSTRATION |

Two different variances appear. `log_wealth_variance` is an *ensemble* variance: one person's log
wealth across possible histories, under hypotheses on the factors (no i.i.d. process is
constructed). The pooling results are *cross-sectional*: the spread across people along a single
history, for every history. The like-for-like cross-sectional contrast is `no_pooling_example`:
without pooling the spread can grow without bound; with any `τ > 0` it cannot. That sharing norms
in human societies arose for this reason is a THESIS.

## 4. Gini coefficient (`Gini.lean`)

C. Gini (1912), *Variabilità e mutabilità* [verify]; transfer principle: H. Dalton (1920), "The
measurement of the inequality of incomes", *Economic Journal* 30(119):348–361,
doi 10.2307/2223525. `Gini x = ∑ᵢ∑ⱼ |xᵢ - xⱼ| / (2·N·∑ x)`.

| Claim | Declaration | Status |
|---|---|---|
| Sum of absolute differences; Gini coefficient; transfer of `δ` from `k` to `l` | `absDiffSum`, `gini`, `transfer` | DEFINITION |
| Scale invariance (`c > 0`) | `gini_smul` | BRIDGE |
| `Gini ≥ 0` for nonnegative wealth; `Gini ≤ 1` with positive total | `absDiffSum_nonneg`, `gini_nonneg`, `gini_le_one` | BRIDGE |
| `Gini = 0` iff wealth is equal (positive total) | `gini_eq_zero_iff` | BRIDGE |
| Narrowing a pair symmetrically lowers the summed distance to any point; a transfer does not raise any person's summed distance and keeps the total | `pair_abs_le`, `transfer_dist_le`, `transfer_dist_lt`, `transfer_sum` | BRIDGE (lemmas) |
| **Transfer principle**: moving `δ > 0` from richer `k` to poorer `l` without reversing their order strictly lowers Gini | `gini_transfer_lt` | BRIDGE |
| If everyone holds at least `m`, `Gini ≤ 1 - N·m/T` | `gini_le_of_floor` | PROVED |
| **Pooling caps Gini**: under the pooling rule with `0 < τ ≤ 1`, for every sequence of positive factors, Gini after one or more periods is at most `1 - τ` | `pooled_gini_le` | PROVED |
| Exact Gini of the stationary distribution of the random pooled model | — | THESIS (not attempted) |

## Targets attempted and what did not go through

* All four targets have results.
* Tragedy: the general over-harvesting theorem assumes interior effort, differentiable average
  product and strictly decreasing marginal product; exact factors are for linear average product.
* Ostrom: compliance, minimal sanction and the workable interval are exact; the participation
  constraint is a named premise; escalating (graduated) sanctions across repeated offences are
  THESIS.
* Multiplicative luck: the unbounded ensemble variance needs independence and equal variances;
  the bounded cross-sectional spread (of log shares and of log wealth) under pooling holds
  pathwise. No i.i.d. process is constructed.
* Gini: the stationary Gini of the random pooled model is not computed; the pathwise cap
  `1 - τ` is proved instead.
