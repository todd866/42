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

* **PROVED**: the Lean statement is the claim in the row. A model-specific result in the spirit
  of a published one carries "cf." that source.
* **BRIDGE**: the Lean statement is a classical result, stated faithfully and re-proved here,
  with its source.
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
is already produced (normalised to the untaxed level), future output responds to the rate, and
the ruler weighs the future by `δ`. Only for `δ > 1/2` is `t* < 1`.

| Claim | Declaration | Status |
|---|---|---|
| Revenue `t·(1-t)^ε` per unit of potential output | `revenue` | DEFINITION |
| A ruler who collects every period maximises revenue at `t* = 1/(1+ε) < 1` (`ε > 0`, `t ∈ [0,1]`) | `stationary_tax_max` | PROVED (cf. the standard revenue-maximising tax under constant-elasticity response) |
| Horizon objective with linear response, `(1-δ)t + δt(1-t)`; optimal tax `1` for `δ ≤ 1/2`, `1/(2δ)` otherwise | `horizonObjective`, `optimalTax` | DEFINITION |
| The two branches of `optimalTax` (unfoldings) | `optimalTax_of_le`, `optimalTax_of_gt` | DEFINITION |
| **Optimal tax with horizon** (`δ ≥ 0`): `optimalTax δ ∈ [0,1]` maximises the objective on `[0,1]`; it is `1` (take everything) for `δ ≤ 1/2`, and `1/(2δ) < 1`, the unique maximiser, for `δ > 1/2` | `horizon_tax` | PROVED |
| **Comparative static**: for `1/2 ≤ δ₁ < δ₂`, `t*(δ₂) < t*(δ₁)`, equivalently `1 - t*(δ₁) < 1 - t*(δ₂)` (output is not part of the statement) | `horizon_comparative_static` | PROVED |
| The roving bandit (`δ = 0`): `optimalTax 0 = 1`, and `t = 1` is the unique maximiser of the objective on `[0, 1]` | `roving_bandit` | PROVED |
| Closed-form horizon tax for general `ε` | — | THESIS (not attempted) |

## 2. Circumscription (`Circumscription.lean`)

R. L. Carneiro (1970), "A theory of the origin of the state", *Science* 169(3947):733–738,
doi 10.1126/science.169.3947.733. Stylised: population `P₀·g^t` on arable land `L`; a defeated
household's cost of fleeing to free land is `κ·L/(L - P)` (inverse of the free-land share);
submitting costs the burden `β`. Population is not capped at `L`; once `P ≥ L` exit is impossible.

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
| `n · nashEffort = (n-1)/n · V` (arithmetic of `nashEffort`; the Nash property is not used) | `total_expenditure` | DEFINITION |
| `(n-1)/n · V` rises strictly with `n` (arithmetic) | `total_expenditure_strictMono` | DEFINITION |
| `(n-1)/n · V` tends to `V` as `n → ∞` (arithmetic) | `total_expenditure_tendsto` | DEFINITION |
| `(n-1)V/n²` is the only symmetric equilibrium (`e ≥ 0`), so total expenditure at the symmetric equilibrium is exactly `(n-1)/n · V` (with the arithmetic rows above) | `nash_unique` | BRIDGE |
| Per position: `n · nashEffort (K·v) / K = (n-1)/n · v`, and `(n-1)/n · v` rises strictly with `n` (arithmetic of `nashEffort`; `K` cancels) | `waste_per_position` | DEFINITION |
| **Each aspirant's payoff at the symmetric equilibrium is `V/n²`** | `nash_rent` | BRIDGE |
| Elite overproduction drives historical instability | — | THESIS |

## 4. A flat measure of power is not a flat order (`FlatPower.lean`)

Power-side companion to the general statement that a flat measure does not imply a flat order,
announced as `Anthro.Codes.MeasuredFlatness` in the `codes` branch's DEMOGRAPHY.md. That module
was not present on `codes` (or `lifehistory`) when this was written; this file proves only the
coalition-specific iff and the identifiability contrast, not the general statement. Two coordinates of status per person:
dominance display `d` (measured) and influence `f` (not measured). Built on the reverse dominance
model of `docs/POWER.md` section 2.

| Claim | Declaration | Status |
|---|---|---|
| Measured displays `min (d i) c` if the coalition responds, `d i` if not; flatness | `shown`, `Flat` | DEFINITION |
| The coalition caps the display coordinate only; influence is untouched (so its order is the same in both regimes, by construction) | built into `shown` | NAMED PREMISE |
| The coalition responds iff a stable suppressing coalition exists; the coalition's `Params` are tied to the display profile only through `responds` | hypothesis `hcoord` | NAMED PREMISE |
| **Displays are flat iff the coalition responds** (displays `≥ c`, not already all equal) | `displays_flat_iff_responds` | PROVED |
| **Under `hcoord`, displays are flat iff `kmin ≤ n` and `p.c ≤ p.g`** (coalition cost against gain; the exact stable-coalition condition; displays `≥` cap `c`, not already all equal) | `displays_flat_iff_stable` | CONDITIONAL (premise `hcoord`) |
| Displays track influence: `d i < d j ↔ f i < f j` | `Tracks` | DEFINITION |
| **With the coalition, no rule reading measured displays recovers the influence order** of two distinct people across societies whose displays track influence and every display is `≥` the cap `c` | `influence_order_not_identifiable` | PROVED |
| **Identifiability iff no coalition**: over the same societies (displays track influence, every display `≥` cap `c`), such a rule exists iff the coalition does not respond | `influence_order_identifiable_iff` | PROVED |
| Witness: with the coalition, a society with a strict influence order shows flat displays | `flat_over_strict_order` | ILLUSTRATION |
| Forager bands that look egalitarian on measured contests retain influence hierarchies | — | THESIS (empirical; not addressed) |

## Targets attempted and what did not go through

* Olson: closed form for the horizon tax only with linear effort response; the general-`ε`
  closed form is for the full-horizon (stationary) ruler.
* Circumscription: exact crossing time proved; the state-formation reading is THESIS.
* Elite contest: the symmetric equilibrium is proved unique among symmetric profiles; asymmetric
  equilibria are not ruled out. Waste per position depends on `n` only. Writing `V = K·v`, each
  aspirant's rent `V/n²` is `K·v/n²` and falls as aspirants outgrow positions; that reading is
  a substitution, not a separate lemma.
* Flat power: "influence order unaffected" is a premise of the model (the coalition caps one
  coordinate only), not a theorem; the theorems are the flatness iff and the identifiability
  contrast.
