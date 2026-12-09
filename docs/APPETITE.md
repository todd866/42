# Appetite and body stores: set points, ratchets, rebound and binge cycles, in Lean 4

Models in [`lean/Anthro/Appetite/`](../lean/Anthro/Appetite/) (aggregator `Anthro.Appetite`).
The modules cover the control of body energy stores by intake feedback, an asymmetric
defence of stores that drifts upward, the rebound after restriction, and a binge–restrict
cycle. They model regulatory logic only. Nothing here is a claim about the effect of any
treatment or drug. All concern people. Every clinical reading is **THESIS** and is kept out
of theorem statements.

Related work: [`MEDICINE.md`](MEDICINE.md) (`Anthro.Medicine.Mismatch`, a reserve set-point
tuned to an ancestral environment and its cost in a modern one) and [`MIND.md`](MIND.md).

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (42 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE only where
the model is faithful to the source.

---

## 1. Set point versus settling point — `Anthro.Appetite.SetPoint`

Speakman et al. 2011, *Set points, settling points and some alternative models: theoretical
options to understand how genes and environments combine to regulate body adiposity*,
Disease Models & Mechanisms 4, 733–745 [verify]; Kennedy 1953, *The role of depot fat in the
hypothalamic control of food intake in the …* [title abridged], Proceedings of the Royal
Society B 140, 578–592 [verify].

**Model (DEFINITION).** The store `E` changes as `dE/dt = I(E, s) − X(E)`, intake minus
expenditure, where `s` is the gain of a satiety signal from the store. General form:
`g = I − X` continuous and strictly decreasing on `[a, b]` with `g(a) ≥ 0 ≥ g(b)`. Linear
form: `I = α + e − s E` (`e` an environmental push such as food availability) and
`X = c + k E`, `k > 0`. A settling-point model has `s = 0`. The loop gain is `G = s/k`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `exists_unique_eq` | General form: exactly one equilibrium in `[a, b]` | PROVED | — |
| `stable_sign` | Below the equilibrium the store rises, above it the store falls | PROVED | — |
| `eq_strictAnti_gain` | If raising `s` strictly lowers intake at every store in `[a, b]`, the equilibrium falls strictly | PROVED | — |
| `Estar` | Linear equilibrium `(α + e − c)/(s + k)` | DEFINITION | — |
| `Estar_eq` | `Estar` balances intake and expenditure | PROVED | — |
| `hasDerivAt_Estar_gain` | `dE*/ds = −E*/(s + k)` | PROVED | — |
| `Estar_strictAnti_gain` | `α + e > c`: `E*` falls strictly as `s` rises | PROVED | — |
| `settling_shift` | `s = 0`: the equilibrium moves by exactly `Δ = (e₂ − e₁)/k` | PROVED | — |
| `feedback_attenuation` | `s ≥ 0`: it moves by exactly `Δ / (1 + G)` | PROVED | — |
| `traj` | `E* + (E₀ − E*) e^{−(s+k)t}` | DEFINITION | — |
| `trajectory_solves` | `traj` starts at `E₀` and solves the linear equation | PROVED | — |
| `trajectory_tendsto` | `traj` tends to `E*` | PROVED | — |

The exact derivative is for the linear form only; the general form gives existence,
uniqueness, stability and the direction of change. "One-for-one" is a convention: measuring
the environmental change in store units, as `Δ`, the settling point moves by exactly `Δ`.
Feedback divides that shift by one plus the loop gain.

THESIS (not proved): much of the debate over whether body weight has a set point or a
settling point is a debate over the size of `G`. GLP-1 receptor agonists are thought to act
partly through satiety signalling; in this model that would be a rise in `s`, which lowers
`E*` and damps the response to the environment. The model says nothing about the size of
any such effect.

---

## 2. Asymmetric defence: the ratchet — `Anthro.Appetite.Ratchet`

Speakman 2007, *A nonadaptive scenario explaining the genetic predisposition to obesity: the
"…" hypothesis* [title abridged], Cell Metabolism 6, 5–12 [verify]; Speakman 2008, *Thrifty
genes for obesity, an attractive but flawed idea, and an alternative perspective: the
'drifty gene' hypothesis*, International Journal of Obesity 32, 1611–1617 [verify].

**Model (DEFINITION).** The store moves by `±1` each period with probability `1/2` each. At
or below the lower intervention point `L` a downward push is resisted with probability
`β_L`; at or above the upper point `U` an upward push is resisted with probability `β_U`. The
law after `t` periods is given by expectations, `law t f = ∑ w(E) (Kᵗ f)(E)` from an initial
finite distribution, with `K` the one-period operator. `probLe t L` and `probGe t U` are the
probabilities of the two defended regions.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `K` | One-period transition operator on functions of the store | DEFINITION | — |
| `law` | Expectation after `t` periods | DEFINITION | — |
| `mean` | Expected store after `t` periods | DEFINITION | — |
| `probLe` | Probability of `E ≤ L` after `t` periods | DEFINITION | — |
| `probGe` | Probability of `E ≥ U` after `t` periods | DEFINITION | — |
| `K_const` | `K` fixes constants (mass is conserved) | PROVED (helper) | — |
| `K_id_sub` | Expected one-period change from `E` is `(β_L [E ≤ L] − β_U [E ≥ U])/2` | PROVED (helper) | — |
| `K_lin` | `K` is linear | PROVED (helper) | — |
| `iter_lin` | Iterates of `K` are linear | PROVED (helper) | — |
| `law_succ` | One more period is one more application of `K` | PROVED (helper) | — |
| `law_lin` | `law t` is linear | PROVED (helper) | — |
| `drift_exact` | `mean(t+1) − mean(t) = (β_L probLe t L − β_U probGe t U)/2` | PROVED | — |
| `mean_total` | `mean t − mean 0 = ½ ∑_{s<t} (β_L probLe s L − β_U probGe s U)`, any strengths | PROVED | — |
| `K_nonneg` | `β`s in `[0, 1]`: `K` preserves non-negativity | PROVED (helper) | — |
| `probLe_nonneg` | `probLe ≥ 0` | PROVED (helper) | — |
| `ratchet` | `β_U = 0`, `0 ≤ β_L ≤ 1`: the expected store never falls and has risen by exactly `(β_L/2) ∑_{s<t} probLe s L` | PROVED-WEAKER | — |
| `ratchet_strict` | Moreover `β_L > 0` and positive initial mass at or below `L`: a strict rise in the first period | PROVED | — |

`ratchet` is PROVED-WEAKER because it assumes no upper defence at all, where a weak upper
defence would be the more general statement. With `β_U > 0` the expected store can fall (start at `U`). The exact
account for any strengths is `mean_total`: the store drifts up while the lower defence is
engaged more, weighted by strength, than the upper.

THESIS (not proved): the human store is defended hard against loss and weakly against gain.
Where food was scarce the upper defence was seldom engaged, so its weakness cost little. In
an environment that pushes stores up, the same asymmetry yields steady upward drift. This
is the mismatch of `Anthro.Medicine.Mismatch`, where a setting tuned to an ancestral
environment carries a stated cost in a modern one.

---

## 3. Restriction and the rebound — `Anthro.Appetite.Rebound`

Dulloo, Jacquet & Montani 2012, *How dieting makes some fatter: from a perspective of human
body composition autoregulation*, Proceedings of the Nutrition Society 71, 379–389 [verify];
Rosenbaum & Leibel 2010, *Adaptive thermogenesis in humans*, International Journal of
Obesity 34, S47–S55 [verify].

**Model (DEFINITION).** After restriction ends the store is `D > 0` below `E*`. With
`y = E − E*`: `dy/dt = −s y + A e^{−λt}`, `y(0) = −D`. Here `s` is the store's whole
relaxation rate as intake recovers (`s + k` in §1), and `A e^{−λt}` is the adaptive fall in
expenditure, fading at rate `λ`. With `c = s − λ` and `Φ_c(t) = (e^{ct} − 1)/c` (`t` when
`c = 0`), the solution is `y(t) = e^{−st}(−D + A Φ_c(t))`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Φ` | `(e^{ct} − 1)/c`, and `t` when `c = 0` | DEFINITION | — |
| `traj` | `e^{−st}(−D + A Φ_c(t))` | DEFINITION | — |
| `hasDerivAt_Φ` | `Φ_c′(t) = e^{ct}` | PROVED (helper) | — |
| `Φ_strictMono` | `Φ_c` is strictly increasing | PROVED (helper) | — |
| `Φ_zero` | `Φ_c(0) = 0` (unfolds the definition) | DEFINITION | — |
| `traj_solves` | `traj` starts at `−D` and solves the equation | PROVED | — |
| `traj_pos_iff` | `y(t) > 0 ↔ D < A Φ_c(t)` | PROVED (helper) | — |
| `traj_neg_iff` | `y(t) < 0 ↔ A Φ_c(t) < D` | PROVED (helper) | — |
| `Φ_lt_of_neg` | `c < 0`: `Φ_c(t) < 1/(−c)` | PROVED (helper) | — |
| `tReturn` | `log(1 + cD/A)/c`, and `D/A` when `c = 0` | DEFINITION | — |
| `Φ_tReturn` | At `tReturn`, `Φ_c = D/A` | PROVED (helper) | — |
| `return_time` | `A, D > 0`, `1 + cD/A > 0`: `y(t*) = 0` at `t* = tReturn > 0`, `y < 0` before and `y > 0` after | PROVED | — |
| `no_return` | `1 + cD/A ≤ 0`: `y(t) < 0` for all `t` | PROVED | — |
| `overshoot_iff` | The store ever rises above `E*` iff `λ ≤ s` or `D(λ − s) < A` | PROVED | — |
| `overshoot_every_deficit_iff` | It overshoots after every deficit `D > 0` iff `λ ≤ s` | PROVED | — |

The common reading, that the rebound overshoots when the adaptive saving fades no faster
than intake recovers (`λ ≤ s`), is exact in the form `overshoot_every_deficit_iff`: the
rebound overshoots after every deficit iff `λ ≤ s`, equal rates included. For one given
deficit the exact condition is `overshoot_iff`, which also allows faster fading with a large
enough amplitude. Every return to `E*` overshoots, because the saving is still positive when
the store gets back.

THESIS (not proved): weight regain after dieting, and gain beyond the starting weight, follow
from expenditure that stays suppressed after intake has recovered. Whether that holds in a
given person depends on rates this model takes as given.

---

## 4. The binge–restrict cycle — `Anthro.Appetite.BingeCycle`

Polivy & Herman 1985, *Dieting and binging: a causal analysis*, American Psychologist 40,
193–201 [verify]; Fairburn, Cooper & Shafran 2003, *Cognitive behaviour therapy for eating
disorders: a "transdiagnostic" theory and treatment*, Behaviour Research and Therapy 41,
509–528 [verify].

**Model (DEFINITION).** During restriction hunger builds as `dh/dt = r − κ h` (stricter
restriction, larger `r`; relaxation `κ > 0`) from `h₀`. A binge starts when `h` reaches
`θ > h₀`, lasts a fixed time `τ` and resets hunger to `h₀`. The binge duration and reset are
assumed, not derived, so the cycle period is `T + τ` by construction.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `hunger` | `r/κ + (h₀ − r/κ) e^{−κt}` | DEFINITION | — |
| `T` | `(log(r − κh₀) − log(r − κθ))/κ` | DEFINITION | — |
| `period` | `T + τ` | DEFINITION | — |
| `hunger_solves` | `hunger` starts at `h₀` and solves `dh/dt = r − κh` | PROVED | — |
| `hunger_eq` | `hunger = (r − (r − κh₀) e^{−κt})/κ` | PROVED (helper) | — |
| `no_binge` | `r ≤ κθ`, `h₀ < θ`: hunger stays below threshold for all `t ≥ 0` | PROVED | — |
| `hunger_lt_iff` | `κθ < r`, `h₀ < θ`: hunger is below threshold iff `t < T` | PROVED | — |
| `hunger_at_T` | `0 < κ`, `h₀ < θ`, `κθ < r`: hunger reaches the threshold at exactly `T > 0` | PROVED | — |
| `T_strictAnti` | `κθ < r₁ < r₂`: `T(r₂) < T(r₁)` | PROVED | — |
| `hasDerivAt_T` | `0 < κ`, `h₀ < θ`, `κθ < r`: `dT/dr = (1/(r − κh₀) − 1/(r − κθ))/κ < 0` | PROVED | — |
| `period_strictAnti` | The period falls strictly as `r` rises (adds `τ` to `T_strictAnti`) | ILLUSTRATION | — |

A binge happens at all iff restriction outpaces relaxation at the threshold, `r > κθ`. Past
that point, tighter restriction shortens the interval between binges, at the exact rate
given by `hasDerivAt_T`.

THESIS (not proved): in bulimia nervosa and binge-eating disorder, strict dietary restraint
drives the hunger that ends in a binge, and tighter restraint brings binges sooner. On this
reading, loosening restraint below `κθ` would stop the cycle in the model. Whether and how
that applies to a person is a clinical question the model does not settle.

---

## Where this runs counter to the program's ontology

What the source gets right: body energy stores are regulated, not simply passive; intake
responds to the state of the store with a lag; restriction can raise later drive; and an
asymmetric defence (stronger against loss than gain) predicts an upward drift. These are the
content of the set-point, ratchet, rebound and binge-cycle results, which are exact for the
stated models.

Where it runs counter. (i) The store is one scalar `E` with a feedback law around a set
point. Appetite and body composition are high-dimensional: hormonal, neural, social and
environmental processes interact, and `E` is a low-dimensional record of them. The proved
dynamics bind the proxy; any transfer to a person is THESIS. (ii) The ratchet is stated in
discrete steps with fixed defence strengths; real regulation is continuous and its strengths
change with context and with the history of the individual. (iii) Feedback gains, thresholds
and adaptive fading rates are constants. Natural variation in them between people and within
one person over time is not modelled. (iv) The binge-restrict cycle treats restraint and
hunger as two coupled quantities with one threshold; it omits what a person does and
experiences around eating that is not captured by those two numbers. (v) A set point is a
modelling device: the model has a fixed point because it was built with one, and whether the
body has a literal target value is a separate question the theorems do not settle.

None of this makes the theorems false. It limits what they say about real eating behaviour,
and nothing here is a claim about a treatment.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `SetPoint` | 10 | 2 |
| `Ratchet` | 12 | 5 |
| `Rebound` | 12 | 3 |
| `BingeCycle` | 8 | 3 |

Theorem counts include helper lemmas. Labels on the rows of this document: PROVED 24,
PROVED (helper) 15, PROVED-WEAKER 1, ILLUSTRATION 1, DEFINITION 14, plus four THESIS
paragraphs.
