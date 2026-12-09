# Contracts: moral hazard, efficiency wages, ownership and tournaments

Continues `docs/ECONOMICS.md` to `ECONOMICS4.md`. Library: `lean/FortyTwo/Economics/`
(aggregator `lean/FortyTwo/Economics.lean`; every module is listed in `lean/FortyTwoAudit.lean`).
There is no `sorry`, `axiom` or `native_decide`. `#print axioms` on each headline theorem shows
only `propext`, `Classical.choice` and `Quot.sound`.

Labels:

* **BRIDGE**: a classical result, stated faithfully and re-proved.
* **PROVED**: new as stated here.
* DEFINITION, PROVED-WEAKER, CONDITIONAL, NAMED PREMISE, ILLUSTRATION and THESIS as before.

Individuals decide throughout. For an employer, that means the owners and the managers they
hire; the agent, the worker and the bargaining parties are persons too.

## 1. Moral hazard with linear contracts (`FortyTwo.Economics.PrincipalAgent`)

An owner pays an agent `α + β x` for output `x ∼ N(e, v)`. Effort costs `k e²/2`, and the agent
has CARA utility with coefficient `r`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `expUtil`, `certEquiv`, `ce` | Expected CARA utility under normal output; certainty equivalent; its closed form. | DEFINITION | |
| `expUtil_eq` | Expected utility is `-exp(-r·ce)`, computed from the Gaussian moment generating function (`mgf_id_gaussianReal`). | PROVED (helper) | |
| `cara_certainty_equivalent` | The certainty equivalent is `α + β e - k e²/2 - r v β²/2`. | BRIDGE | standard CARA–normal |
| `agent_effort` | The agent's unique best effort is `β/k`. | PROVED | |
| `expected_profit` | The owner's expected profit is `e - α - β e` (a Gaussian integral). | PROVED | |
| `betaStar`, `profit`, `Accepts`, `alphaBind` | `β* = 1/(1+rkv)`; the profit at the agent's best effort; acceptance; the fixed pay that makes the agent indifferent. | DEFINITION | |
| `optimal_contract` | `(alphaBind β*, β*)` is accepted. Every accepted linear contract earns at most its profit, with equality only at `β = β*`. | BRIDGE | Holmström and Milgrom (1987) |
| `betaStar_strictAnti_r`, `betaStar_strictAnti_v` | `β*` falls strictly with risk aversion and with output variance. | PROVED | |
| `betaStar_pos`, `betaStar_ge` | `β* > 0` at all finite parameters. While `r k v ≤ M`, `β* ≥ 1/(1+M)`. | PROVED | |
| `betaStar_tendsto_r`, `betaStar_tendsto_v` | `β* → 0` as `r → ∞` (for `k v > 0`) or as `v → ∞` (for `r k > 0`). | PROVED | |
| `betaStar_eq_one_iff` | `β* = 1` iff `r v = 0`. | PROVED | |

So full insurance (`β = 0`) is never optimal at finite parameters. It is reached only in the limit
`r k v → ∞`, which happens as `r → ∞` or `v → ∞`. The "iff" is the pair: `betaStar_ge` gives the
bound away from 0, and the two limits give the approach to 0.

## 2. Efficiency wages (`FortyTwo.Economics.EfficiencyWage`)

The model runs in discrete time. Effort costs `e`. A shirker is caught with probability `q`.
Jobs separate for outside reasons with probability `b`, and an unemployed worker is hired with
probability `a`. Unemployment pays `w̄`, and `δ = 1/(1+r)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Bellman`, `shirkValue` | The Bellman equations of a non-shirking worker and an unemployed one; the value of shirking for one period. | DEFINITION | Shapiro and Stiglitz (1984) |
| `bellman_exists` | The equations have a solution (non-vacuity). | PROVED | |
| `noShirk_iff` | Shirking does not pay iff `w ≥ w̄ + e + e(r + a + b)/((1-b)q)`. | BRIDGE (discrete-time version) | Shapiro and Stiglitz (1984) |
| `hire_rate` | With steady-state flows `a u = b(1-u)`, `a + b = b/u`. | PROVED | |
| `nsWage`, `noShirk_iff_unemployment` | The no-shirking wage at unemployment rate `u`: `ŵ(u) = w̄ + e + e(r + b/u)/((1-b)q)`. | DEFINITION; BRIDGE | Shapiro and Stiglitz (1984) |
| `wage_tendsto_atTop` | `ŵ(u) → ∞` as `u → 0⁺`. | PROVED | |
| `discipline_needs_unemployment` | For every wage there is a positive unemployment rate below which workers shirk. | PROVED | |

The continuous-time condition is `w ≥ w̄ + e + (e/q)(r + b/u)`. The discrete timing adds the
factor `1/(1-b)`, because a dismissed shirker would have separated anyway with probability `b`.

## 3. Incomplete contracts and ownership (`FortyTwo.Economics.PropertyRights`)

Persons `A` and `B` invest `x` and `y` at costs `x²/2` and `y²/2`. Trade is worth `V = a x + b y`.
The owner of the asset keeps a share `θ` of the value of her own investment if bargaining fails.
Ex post, the surplus is split by Nash bargaining.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Owner`, `outA`, `outB`, `value`, `payA`, `payB`, `IsEq`, `shareA`, `shareB`, `surplus`, `eqSurplus` | The model, its payoffs, its investment equilibrium and total surplus. | DEFINITION | Grossman and Hart (1986), Hart and Moore (1990) |
| `nash_split` | With transferable utility, the Nash product is maximised exactly at the equal split of the surplus above the outside options. | BRIDGE | Nash (1950) |
| `payA_eq`, `payB_eq` | Each payoff separates into the person's own investment terms. | PROVED (helper) | |
| `investment_equilibrium` | The investment game has a unique Nash equilibrium. The owner invests `(1+θ)/2` of her marginal value, a non-owner `1/2`. | PROVED | |
| `first_best` | Surplus is maximised exactly at `x = a`, `y = b`. | PROVED | |
| `underinvestment` | For `θ < 1` both persons underinvest under every ownership structure. | BRIDGE | hold-up, Grossman and Hart (1986) |
| `ownership_gap` | `W(A owns) - W(B owns) = (a² - b²) θ (2-θ)/8`. | PROVED | |
| `ownership_beats_none` | Either party owning beats no owner, by `a²θ(2-θ)/8` (when `A` owns) or `b²θ(2-θ)/8` (when `B` owns). | PROVED | |
| `owner_choice` | For `θ ∈ (0,1]`, `A` owning beats `B` owning iff `a > b`: the asset goes to the person whose investment matters more. | BRIDGE (stylised) | Hart and Moore (1990) |

Link to law: `FortyTwo.Law.Enforcement.Holdup` (law and law2 branches) treats hold-up of payment
*after* performance: the litigation discount, reach, shame and a shared record. This module
treats hold-up of the returns to investment made *before* trade, and ownership as the remedy.

## 4. Tournaments (`FortyTwo.Economics.Tournament`)

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `payoff` | `W₂ + Δ G(e_i - e_j) - c(e_i)`, where `G` is the distribution function of the outcome difference. | DEFINITION | Lazear and Rosen (1981) |
| `symmetric_foc` | At an interior symmetric equilibrium, `Δ g(0) = c'(e₀)`. | PROVED | |
| `efficient_spread` | If efficient effort `e*` (`c'(e*) = p`) is the symmetric equilibrium effort, then `Δ = c'(e*)/g(0)`: marginal cost over the density of the outcome difference at 0. | BRIDGE (necessary condition) | Lazear and Rosen (1981) |
| `uniformCDF`, `uniformCDF_hasDerivAt` | An outcome difference uniform on `[-s,s]`, which has density `1/(2s)` at 0. | DEFINITION; PROVED | |
| `uniform_tournament` | With cost `k e²/2` and spread `Δ = 2sp`, effort `e* = p/k` is a best response to itself among all `e ≥ 0`, provided `e* ≤ 2s`. | PROVED | |
| `uniform_dropout` | If `e* > 2s`, zero effort beats `e*`, so that spread does not sustain efficient effort. | PROVED | |

Link: `Unification.Anthro.States.EliteContest` (states branch) is Tullock's lottery contest for
elite positions. A tournament is the rank-order contest technology.

## Prior art

* **Mathlib:** a grep of Mathlib, Archive and Counterexamples for `principal-agent`,
  `moral hazard`, `efficiency wage`, `shirking`, `hold-up`, `tournament` and `Lazear` gave no
  hits. Mathlib does supply the Gaussian moment generating function and mean used in section 1.
* **Web:** EconLib4 (edu-ap.github.io/EconLib4) lists a Lean 4 ContractTheory module covering
  principal–agent moral hazard. I could not confirm its proofs or whether it covers the
  Holmström–Milgrom linear case [verify]. No formalisation of efficiency wages, property-rights
  ownership or rank-order tournaments was found.

## Not done

* Tournaments: sufficiency of the first-order condition for a general distribution of the outcome
  difference. It is proved only for the uniform case.
* Principal–agent: optimality is over linear contracts. That linear contracts are optimal in the
  dynamic Holmström–Milgrom model is not formalised.
