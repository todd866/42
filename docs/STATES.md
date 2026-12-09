# Rulers, elites and producers in Lean 4

Lean library: [`lean/Anthro/States/`](../lean/Anthro/States/), aggregator
[`lean/Anthro/States.lean`](../lean/Anthro/States.lean). Namespaces
`Unification.Anthro.States.{Olson, Circumscription, EliteContest, FlatPower}`. Build with
`cd lean && lake build Anthro.States`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. A state is never an agent. The actors are persons: a ruler,
producers, defeated households, elite aspirants, members of a coalition.

## Status legend

* **PROVED**: the Lean statement is the claim in the row, and the statement is new here.
* **BRIDGE**: a classical result re-proved here, with its source.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.

---

## 1. Roving and stationary bandits (`Olson.lean`)

M. Olson (1993), "Dictatorship, democracy, and development", *American Political Science Review*
87(3):567–576, doi 10.2307/2938736. A ruler taxes producers at rate `t`; output falls as the tax
rises. The horizon model is a stylised reading of Olson, not his equations: this period's output
is already produced, future output responds to the rate, and the ruler weighs the future by `δ`.

| Claim | Declaration | Status |
|---|---|---|
| Revenue `t·(1-t)^ε` per unit of potential output | `revenue` | DEFINITION |
| A ruler who collects every period maximises revenue at `t* = 1/(1+ε) < 1` (`ε > 0`, `t ∈ [0,1]`) | `stationary_tax_max` | BRIDGE (revenue-maximising tax) |
| Horizon objective with linear response, `(1-δ)t + δt(1-t)`; optimal tax `1` for `δ ≤ 1/2`, `1/(2δ)` otherwise | `horizonObjective`, `optimalTax` | DEFINITION |
| The two branches of `optimalTax` | `optimalTax_of_le`, `optimalTax_of_gt` | PROVED |
| **Optimal tax with horizon** (`δ ≥ 0`): `optimalTax δ ∈ [0,1]` maximises the objective on `[0,1]`; it is `1` (take everything) for `δ ≤ 1/2`, and `1/(2δ) < 1`, the unique maximiser, for `δ > 1/2` | `horizon_tax` | PROVED |
| **Comparative static**: for `1/2 ≤ δ₁ < δ₂`, `t*(δ₂) < t*(δ₁)` and future output `1 - t*` is strictly higher | `horizon_comparative_static` | PROVED |
| The roving bandit (`δ = 0`) takes everything, uniquely | `roving_bandit` | PROVED |
| Closed-form horizon tax for general `ε` | — | not attempted |

## 2. Circumscription (`Circumscription.lean`)

R. L. Carneiro (1970), "A theory of the origin of the state", *Science* 169(3947):733–738,
doi 10.1126/science.169.3947.733. Stylised: population `P₀·g^t` on arable land `L`; a defeated
household's cost of fleeing to free land is `κ·L/(L - P)` (inverse of the free-land share);
submitting costs the burden `β`.

| Claim | Declaration | Status |
|---|---|---|
| Parameters, population, exit cost, `ExitProfitable` (land free and exit cost `≤ β`), level `X = L(1-κ/β)/P₀`, crossing time `T` (`0` if `X < 1`, else `⌊log X / log g⌋₊ + 1`), standing assumptions | `Params`, `pop`, `exitCost`, `ExitProfitable`, `level`, `crossing`, `Valid` | DEFINITION |
| Exit is profitable iff `P t ≤ L·(1 - κ/β)` | `exitProfitable_iff_pop` | PROVED |
| **Exact crossing time**: exit is profitable iff `t < T` | `exitProfitable_iff_lt_crossing` | PROVED |
| Before `T` defeated households flee; from `T` on they submit, for ever | `submit_forever_after` | PROVED |
| This crossing is how states began | — | THESIS |

## 3. Elite overproduction as a contest (`EliteContest.lean`)

In the style of Turchin's elite overproduction, modelled as a Tullock lottery contest:
G. Tullock (1980), "Efficient rent seeking", in *Toward a Theory of the Rent-Seeking Society*,
Texas A&M University Press (reprint doi 10.1007/978-1-4757-5055-3_2) [verify original
pagination]. `n` aspirants spend `x i` for `K` positions of value `v` (prize `V = K·v`), each
receiving the share `x i / ∑ x`.

| Claim | Declaration | Status |
|---|---|---|
| Payoff `V·x/(x+S) - x`; symmetric effort `(n-1)V/n²` | `payoff`, `nashEffort` | DEFINITION |
| With `n ≥ 2`, `V > 0`, `(n-1)V/n²` each is a symmetric Nash equilibrium | `tullock_nash` | BRIDGE |
| **Total expenditure is exactly `(n-1)/n · V`** | `total_expenditure` | BRIDGE |
| It rises strictly with `n` | `total_expenditure_strictMono` | BRIDGE |
| It tends to the whole prize as `n → ∞` | `total_expenditure_tendsto` | BRIDGE |
| **Per position**: expenditure is `(n-1)/n · v`, rising strictly as aspirants outgrow a fixed number of positions | `waste_per_position` | PROVED |
| Uniqueness of the symmetric equilibrium | — | not proved |
| Elite overproduction drives historical instability | — | THESIS |

## 4. A flat measure of power is not a flat order (`FlatPower.lean`)

Power-side companion to the life-history statement that a flat measure does not imply a flat
order (on a separate branch; not duplicated here). Two coordinates of status per person:
dominance display `d` (measured) and influence `f` (not measured). Built on the reverse dominance
model of `docs/POWER.md` section 2.

| Claim | Declaration | Status |
|---|---|---|
| Measured displays `min (d i) c` if the coalition responds, `d i` if not; flatness | `shown`, `Flat` | DEFINITION |
| The coalition caps the display coordinate only; influence is untouched (so its order is the same in both regimes, by construction) | built into `shown` | NAMED PREMISE |
| The coalition responds iff a stable suppressing coalition exists | hypothesis `hcoord` | NAMED PREMISE |
| **Displays are flat iff the coalition responds** (displays `≥ c`, not already all equal) | `displays_flat_iff_responds` | PROVED |
| **Under `hcoord`, displays are flat iff `kmin ≤ n` and `c₀ ≤ g`** (the exact stable-coalition condition) | `displays_flat_iff_stable` | CONDITIONAL (premise `hcoord`) |
| Displays track influence: `d i < d j ↔ f i < f j` | `Tracks` | DEFINITION |
| **With the coalition, no rule reading measured displays recovers the influence order** of two distinct people across societies whose displays track influence | `influence_order_not_identifiable` | PROVED |
| **Without the coalition, comparing measured displays recovers it exactly** for the same societies | `influence_order_identifiable_without_coalition` | PROVED |
| Forager bands that look egalitarian on measured contests retain influence hierarchies | — | THESIS (empirical; not addressed) |

## Targets attempted and what did not go through

* Olson: closed form for the horizon tax only with linear effort response; the general-`ε`
  closed form is for the full-horizon (stationary) ruler.
* Circumscription: exact crossing time proved; the state-formation reading is THESIS.
* Elite contest: symmetric equilibrium shown to be an equilibrium; uniqueness not proved.
* Flat power: "influence order unaffected" is a premise of the model (the coalition caps one
  coordinate only), not a theorem; the theorems are the flatness iff and the identifiability
  contrast.
