# Evolutionary medicine: defences, mismatch, resistance and fever, in Lean 4

Models in [`lean/Anthro/Medicine/`](../lean/Anthro/Medicine/) (aggregator `Anthro.Medicine`).
The modules cover the smoke-detector principle for defences such as fever, vomiting and
anxiety; a stylised mismatch between a reserve set-point tuned to scarcity and a modern food
supply; antibiotic resistance as selection; and why fever is regulated rather than maximal.
All concern human patients and populations. Each model is stated with its assumptions.
Interpretations are **THESIS** and are kept out of theorem statements.

Related work: the error-management decision theory reused in §1 is
`Unification.Anthro.ErrorManagement` (Haselton & Buss 2000), imported from the `nine-fourths`
library and already used by `Anthro.Badge` and `Anthro.Swarm.Readout`. See also
[`REARING.md`](REARING.md) and [`EPIDEMICS.md`](EPIDEMICS.md).

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (28 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE only where
the model is faithful to the source.

---

## 1. The smoke-detector principle — `Anthro.Medicine.SmokeDetector`

Nesse 2005, *Natural selection and the regulation of defenses: a signal detection analysis of
the smoke detector principle*, Evolution and Human Behavior 26, 88–105 [verify]; Haselton &
Buss 2000, *Error management theory: a new perspective on biases in cross-sex mind reading*,
Journal of Personality and Social Psychology 78, 81–91.

Model (DEFINITION): a defence costs `c > 0` whenever it is deployed; if the threat is real
(probability `p`) and the defence is not deployed, the loss is `L > c`. Deploying costs `c`;
holding back costs `p L`. On a finite set of cue values with weights `μ ≥ 0` and posteriors
`p x`, a rule `d` deploys where `d x` is true and costs `∑ μ x · (if d x then c else p x L)`.

**Same theorem, different costs.** A false alarm (deploying when safe) and a miss (holding back
when threatened) are error management's false positive and false negative. The smoke detector
is error management with `cFP = c` and `cFN = L − c`, the miss's cost net of the defence cost
it saves. `smokeCost_eq` shows the two expected costs differ by `c ∑ μ x p x`, which does not
depend on the rule, so error management's optimal rule is the smoke detector's optimal rule.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `defenceCost`, `smokeCost` | Cost of deploying or holding back at posterior `p`; expected cost of a rule | DEFINITION | — |
| `deploy_diff` | Deploy minus hold equals `actCost c p − noActCost (L − c) p` | ILLUSTRATION | — |
| `threshold_eq` | `emtThreshold c (L − c) = c/L` | ILLUSTRATION | — |
| `deploy_iff` | For `0 < c < L`: deploying is strictly better iff `p L > c` (via `emt_act_strict_optimal_iff`; the two costs are `c` and `p L` by definition) | DEFINITION | cf. Nesse 2005 [verify] |
| `smokeCost_eq` | For every rule: smoke-detector cost = error-management cost (`cFP = c`, `cFN = L − c`) `+ c ∑ μ x p x` | PROVED | — |
| `smoke_rule_optimal` | For `0 < c < L`, `μ ≥ 0`: "deploy iff `p x ≥ c/L`" minimises expected cost over every rule (via `emt_rule_minimizes_expectedCost`) | PROVED | — |
| `falseAlarm_mono` | For `0 < c < L₁ ≤ L₂`, `μ ≥ 0`, `p ≤ 1`: the optimal rule's false-alarm mass is weakly larger at `L₂` | PROVED | — |
| `falseAlarm_all` | If `c/L ≤ p x` at every cue, the optimal rule alarms in every safe state: false-alarm mass `= ∑ μ x (1 − p x)` | PROVED | — |

The library module `Anthro.Decisions.ErrorManagementSDT` (`sdt_optimal_criterion`, in
`lean/Anthro/Decisions/ErrorManagementSDT.lean`) places the same cost-weighted criterion on an
equal-variance Gaussian cue; with `cFP = c` and `cFN = L − c` it gives the smoke detector's
criterion on such a cue. It is not imported here; the finite-cue results above stand on
`Unification.Anthro.ErrorManagement` alone.

What the two theorems say, and no more: on a finite set of cues, the false-alarm mass of the
optimal rule is weakly increasing in `L` at fixed `c` (`falseAlarm_mono`), and once `c/L` is at
most every posterior it equals `∑ μ x (1 − p x)` (`falseAlarm_all`).

THESIS (not proved): that most anxiety, like most fever or vomiting, is a false alarm by
design, the expected outcome of a well-calibrated defence against rare, costly threats. The
theorems say only that the optimal rule's false-alarm mass weakly rises with `L` at fixed `c`,
and reaches `∑ μ x (1 − p x)` once `c/L` is at most every posterior.

## 2. Mismatch: a reserve set-point tuned to scarcity — `Anthro.Medicine.Mismatch`

Neel 1962, *Diabetes mellitus: a "thrifty" genotype rendered detrimental by "progress"?*,
American Journal of Human Genetics 14, 353–362 [verify]; Hales & Barker 1992, *Type 2
(non-insulin-dependent) diabetes mellitus: the thrifty phenotype hypothesis*, Diabetologia 35,
595–601 [verify]; Gluckman & Hanson 2006, *Mismatch: Why Our World No Longer Fits Our Bodies*,
Oxford University Press [verify].

Model (DEFINITION): a person regulates an energy reserve to a set-point `θ`. The reserve
needed to come through lean periods is uniform on `[μ − w, μ + w]`. Each unit of shortfall
costs `a > 0` and each unit of surplus carried costs `b > 0`; the stated asymmetry is `a ≥ b`.
The expected loss is `ℓ(θ) = (1/(2w)) ∫_{μ−w}^{μ+w} (a·max(x − θ, 0) + b·max(θ − x, 0)) dx`.
Scarcity means a higher `μ`. The results concern set-points inside the support.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `loss`, `thetaStar` | The expected loss; `θ* = μ + w (a − b)/(a + b)` | DEFINITION | — |
| `int_short`, `int_surplus` | `∫_θ^u a (x − θ) dx = a (u − θ)²/2`; `∫_l^θ b (θ − x) dx = b (θ − l)²/2` | PROVED (helper) | — |
| `loss_eq` | For `w > 0` and `θ` in the support: `ℓ(θ) = (a (μ + w − θ)² + b (θ − μ + w)²)/(4w)` | PROVED | — |
| `loss_sub` | For `a, b, w > 0` and `θ` in the support: `ℓ(θ) − ℓ(θ*) = (a + b)(θ − θ*)²/(4w)` | PROVED | — |
| `thetaStar_mem` | `θ*` lies strictly inside `[μ − w, μ + w]` | PROVED | — |
| `loss_min` | `ℓ(θ*) < ℓ(θ)` for every `θ ≠ θ*` in the support | PROVED | — |
| `gap_eq` | `θ*_anc − θ*_mod = (μ_anc − μ_mod) + (w_anc − w_mod)(a − b)/(a + b)` | ILLUSTRATION | — |
| `ancestral_exceeds` | For `0 < b ≤ a`, `μ_anc > μ_mod`, `w_anc ≥ w_mod`: the ancestral optimum is strictly higher | PROVED | — |
| `mismatch_cost` | If the ancestral set-point lies inside the modern support: keeping it in the modern environment costs exactly `(a + b)·gap²/(4 w_mod)` more than the modern optimum (set-points outside the modern support are not covered) | PROVED | — |

THESIS (not proved): that some modern metabolic disease is the cost of reserve regulation
tuned to past scarcity. The model gives the cost of a set-point that has not moved; whether
human set-points have failed to move is an empirical question it does not address.

## 3. Antibiotic resistance as selection — `Anthro.Medicine.Resistance`

Bonhoeffer, Lipsitch & Levin 1997, *Evaluating treatment protocols to prevent antibiotic
resistance*, PNAS 94, 12106–12111; Andersson & Hughes 2010, *Antibiotic resistance and its
cost: is it possible to reverse resistance?*, Nature Reviews Microbiology 8, 260–271.

Model (DEFINITION): without the drug the sensitive strain grows at `r > 0`; the drug, present
a fraction `f` of the time, lowers its rate by `r κ`, with `κ > 0` the kill differential in
units of `r`, so its average rate is `g_S = r (1 − f κ)`. The resistant strain pays a
fitness cost `s` and grows at
`g_R = r (1 − s)` throughout. Each strain grows exponentially from a positive start, and the
odds of resistance are `R/S`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `gS`, `gR`, `odds` | `r (1 − f κ)`; `r (1 − s)`; `R₀ e^{g_R t}/(S₀ e^{g_S t})` | DEFINITION | — |
| `resistant_wins_iff` | For `r, κ > 0`: `g_R > g_S` iff `f > s/κ` | ILLUSTRATION | — |
| `odds_eq` | The odds are `(R₀/S₀) e^{(g_R − g_S) t}` | PROVED | — |
| `odds_strictMono_iff` | For `R₀, S₀, r, κ > 0`: the odds of resistance are strictly increasing in time iff `f > s/κ` (rising odds, not fixation) | PROVED | — |
| `diff_no_drug` | With `f = 0`: `g_R − g_S = −r s` | PROVED (helper) | — |
| `odds_strictAnti_iff` | With no drug, `R₀, S₀, r > 0`: the odds fall strictly over time iff `s > 0` | PROVED | — |
| `odds_tendsto_zero` | With no drug and `r, s > 0`: the odds tend to `0` | PROVED | — |
| `odds_halfLife` | With no drug and `r, s > 0`: the odds halve every `log 2/(r s)` exactly | PROVED | — |

The half-life is exact for the odds; the frequency `R/(R + S)` has no constant half-life. A
resistant strain with no cost (`s = 0`) does not decline when the drug is withdrawn.

## 4. Why fever is regulated, not maximal — `Anthro.Medicine.Fever`

Evans, Repasky & Fisher 2015, *Fever and the thermal regulation of immunity: the immune system
feels the heat*, Nature Reviews Immunology 15, 335–349 [verify]; Nesse & Williams 1994, *Why We
Get Sick: The New Science of Darwinian Medicine*, Times Books [verify].

Model (DEFINITION): body temperature `T ∈ [T₀, T₁]`. The benefit to the host is `κ b(T)`, with
`b` concave and `κ ≥ 0` the pathogen's thermal sensitivity; the cost is `C(T)`, convex. Net
value `W(T) = κ b(T) − C(T)`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `W` | `κ b(T) − C(T)` | DEFINITION | — |
| `max_of_deriv_zero` | A concave function with zero derivative at a point of a set maximises there on the set | PROVED (helper) | — |
| `interior_optimum` | `b` concave and `C` convex on `[T₀, T₁]`, both differentiable, `κ ≥ 0`, `W′(T₀) > 0 > W′(T₁)`: some `T* ∈ (T₀, T₁)` has `κ b′ = C′` and maximises `W` on `[T₀, T₁]` | PROVED | — |
| `optimum_mono` | `b` strictly increasing, `κ₁ < κ₂`, `Tᵢ` maximising `W` at `κᵢ` over a common set: `T₁ ≤ T₂` | PROVED | — |
| `foc` | At a maximiser interior to the set, with `b`, `C` differentiable there: `κ b′(T) = C′(T)` | PROVED (helper) | — |
| `optimum_strictMono` | In addition, `b` and `C` differentiable, both optima interior to the set, and `b′(T₁) > 0`: `T₁ < T₂` (first-order conditions derived via `foc`) | PROVED | — |

The interior optimum uses Darboux's theorem for the derivative, so no continuity of `b′` or
`C′` is assumed. `optimum_mono` needs neither derivatives nor concavity.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `SmokeDetector` | 7 | 2 |
| `Mismatch` | 9 | 2 |
| `Resistance` | 7 | 3 |
| `Fever` | 5 | 1 |

Theorem counts include helper lemmas. Labels on the rows of this document: PROVED 18,
PROVED (helper) 4, ILLUSTRATION 4, DEFINITION 5, plus two THESIS paragraphs.

---

## Where this runs counter to the program's ontology

Each model reduces a high-dimensional, continuously regulated body to one or two scalars,
and the theorems hold only for that reduction.

* **The smoke detector** follows signal detection theory: a fixed posterior `p x` per cue, one
  threat, one defence, a binary choice. In a body, fever, vomiting and anxiety are coupled
  responses whose thresholds move with the state of the whole person, and the variability in
  cues is part of what the person is regulating, not a disturbance laid over a true signal.
  What the framework gets right: when misses cost far more than false alarms, a well-tuned
  defence fires often in safe states, and that is a property of the optimum, not a fault.
* **Mismatch** summarises energy regulation as one set-point against a stationary, uniform
  requirement. Metabolic regulation has many interacting set-points and adapts within a
  lifetime (Hales & Barker's own point about developmental plasticity [verify]), so a fixed
  `θ` is the flat special case. What it gets right: a rule tuned to one environment carries a
  computable cost in another.
* **Resistance** uses two well-mixed strains growing at rates averaged over exposure. Real
  infections are spatially structured, exposure is not a time average, and resistance travels
  between strains on mobile genetic elements. What it gets right: the direction of selection
  is set by exposure against the cost of resistance.
* **Fever** treats host benefit and cost as functions of a single temperature. What it gets
  right: an interior optimum, which is why fever is regulated rather than maximal.

None of these points is formalised here.
