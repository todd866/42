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
| `betaStar_strictAnti_r`, `betaStar_strictAnti_v` | `β*` falls strictly with risk aversion `r ≥ 0` (for `k v > 0`) and with output variance `v ≥ 0` (for `r k > 0`). | PROVED | |
| `betaStar_pos`, `betaStar_ge` | If `0 ≤ r k v`, then `β* > 0`. If `0 ≤ r k v ≤ M`, then `β* ≥ 1/(1+M)`. | PROVED | |
| `betaStar_tendsto_r`, `betaStar_tendsto_v` | `β* → 0` as `r → ∞` (for `k v > 0`) or as `v → ∞` (for `r k > 0`). | PROVED | |
| `betaStar_eq_one_iff` | For `k > 0` and `0 ≤ r k v`, `β* = 1` iff `r v = 0`. | PROVED | |
| `best_effort_eq` | An effort that maximises the agent's certainty equivalent is `β/k`. | PROVED (helper) | |
| `optimal_contract_primitive` | The same optimum in primitives (for `r > 0`): over all `(α, β, e)` with `e` maximising the agent's certainty equivalent (from expected utility) and that equivalent at least `ū`, the owner's Gaussian expected-profit integral is maximised at `β*`, and only there. | BRIDGE | Holmström and Milgrom (1987) |

So full insurance (`β = 0`) is never optimal when `r k v` is finite and nonnegative. It is reached only in the limit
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
| `rent_needed` | Whenever shirking does not pay, the employment rent `V_N - V_U` is at least `e(1+r)/((1-b)q) > 0`. | PROVED | |
| `costless_dismissal` | If `V_U = V_N` and both solve the Bellman equations, a one-period shirker gains exactly `e` (`V_S - V_N = e`). | PROVED | |
| `unemployment_floor` | With `a ≤ 1`, the steady state forces `u ≥ b/(1+b)`. | PROVED | |
| `nsWage` | The formula `ŵ(u) = w̄ + e + e(r + b/u)/((1-b)q)`. | DEFINITION | |
| `noShirk_iff_unemployment` | Under the steady-state flow `a u = b(1-u)` and a Bellman solution, shirking does not pay iff `w ≥ ŵ(u)`. | BRIDGE (discrete-time version) | Shapiro and Stiglitz (1984) |
| `wage_tendsto_atTop` | For `e > 0`, `0 < b < 1`, `q > 0`: `ŵ(u) → ∞` as `u → 0⁺`. This is a statement about the formula in the short-period (rate) reading. | PROVED | |
| `discipline_needs_unemployment` | For `e > 0`, `0 < b < 1`, `q > 0` and every wage there is a positive `u` below which the formula `ŵ(u)` exceeds it. Same reading. | PROVED | |

Caveat. With per-period probabilities `a ≤ 1`, the discrete model cannot reach `u → 0`
(`unemployment_floor`). Inside the model, unemployment disciplines through the cost of job loss:
`rent_needed` and `costless_dismissal`. The limit `u → 0⁺` is the rate reading of `ŵ(u)`, in
which period length shrinks and `a` is a rate.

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
| `underinvestment` | For `θ < 1` and `a, b > 0`, every investment equilibrium (`IsEq`) under any ownership structure has `x < a` and `y < b`: both persons underinvest. | PROVED (stylised corollary of the hold-up idea) | cf. Grossman and Hart (1986) |
| `ownership_gap` | `W(A owns) - W(B owns) = (a² - b²) θ (2-θ)/8`. | PROVED | |
| `ownership_beats_none` | Either party owning beats no owner, by `a²θ(2-θ)/8` (when `A` owns) or `b²θ(2-θ)/8` (when `B` owns). | PROVED | |
| `owner_choice` | For `θ ∈ (0,1]`, `A` owning beats `B` owning iff `a > b`: the asset goes to the person whose investment matters more. | BRIDGE (stylised) | Hart and Moore (1990) |
| (modelling choice) | The owner's outside option is `θ` times the value of her own investment, and a non-owner's is 0. Investment is linear in value and quadratic in cost. | NAMED PREMISE | stylised from Hart and Moore (1990) |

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
| (note) | The uniform example posits the distribution `G` of the outcome difference directly. A uniform difference cannot arise from two independent, identically distributed components, but the general results need only `G`. | | |
| `uniform_tournament` | With cost `k e²/2` and spread `Δ = 2sp`, effort `e* = p/k` is a best response to itself among all `e ≥ 0`, provided `e* ≤ 2s`. | PROVED | |
| `uniform_dropout` | If `e* > 2s`, zero effort beats `e*`, so that spread does not sustain efficient effort. | PROVED | |

Link: `Unification.Anthro.States.EliteContest` (states branch) is Tullock's lottery contest for
elite positions. A tournament is the rank-order contest technology.

## Where this runs counter to the program's ontology

* **Low-dimensional proxies.** Every model here reduces a person's situation to one or two
  scalars (effort `e`, investment `x`, a risk-aversion coefficient `r`) chosen to maximise a
  single payoff. A person is a high-dimensional agent acting on a low-dimensional record of
  her own and others' behaviour. The results hold inside the proxy; they do not say the proxy
  captures what moves a person.
* **Fixed, pre-written payoff functions.** The contract, the wage and the ownership structure
  are taken as given, and agents optimise against them once. Nothing here lets the agents
  re-describe the relationship, which is how real contracts are renegotiated.
* **Output variation as exogenous.** The Gaussian output term in section 1 and the outcome
  difference in section 4 stand for natural variation in what people can achieve. The
  framework treats it as a fixed distribution rather than as part of the process.
* **Discrete rounds.** The efficiency-wage model runs in clocked periods, and
  `unemployment_floor` shows the cost: the limit `u → 0` lies outside the discrete model.
* **What the source gets right.** The incentive-insurance trade-off, the need for a cost of
  job loss, the under-provision of specific investment and the link between spread and
  marginal cost are real and survive the proxy. They are kernel-checked here under the
  stated premises.

## Prior art

* **Mathlib:** a grep of Mathlib, Archive and Counterexamples for `principal-agent`,
  `moral hazard`, `efficiency wage`, `shirking`, `hold-up`, `tournament` and `Lazear` gave no
  hits. Mathlib does supply the Gaussian moment generating function and mean used in section 1.
* **Web, principal–agent:** EconLib4 (edu-ap.github.io/EconLib4) lists a Lean 4 ContractTheory
  module on principal–agent moral hazard. I could not confirm its proofs or whether it covers
  the Holmström–Milgrom linear case [verify].
* **Web, efficiency wages:** no proof-assistant formalisation found. There are lecture notes
  (MIT 14.661, LSE EC423).
* **Web, property rights and hold-up:** no formalisation of Grossman–Hart–Moore found. The Coq
  "assume/guarantee contracts" work (arXiv 2108.13647) is a computer-science notion of contract.
* **Web, tournaments:** no formalisation of Lazear–Rosen found. Nearby formal work: a Lean
  Scarf, Brouwer and Nash pipeline (arXiv 2607.05987), and EconCSLib (arXiv 2606.13306).

## Label counts

| Label | Count |
|---|---|
| BRIDGE | 8 (`cara_certainty_equivalent`, `optimal_contract`, `optimal_contract_primitive`, `noShirk_iff`, `noShirk_iff_unemployment`, `nash_split`, `owner_choice`, `efficient_spread`) |
| PROVED | 25 (including `underinvestment`) |
| PROVED (helper) | 4 |
| DEFINITION | 23 (`nsWage` now its own row) |
| NAMED PREMISE | 1 (in the doc: the outside-option model in property rights) |
| CONDITIONAL, ILLUSTRATION, THESIS, PROVED-WEAKER | 0 |

## Not done

* Tournaments: sufficiency of the first-order condition for a general distribution of the outcome
  difference. It is proved only for the uniform case.
* Principal–agent: optimality is over linear contracts. That linear contracts are optimal in the
  dynamic Holmström–Milgrom model is not formalised.
