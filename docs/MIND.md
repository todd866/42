# Evolutionary psychiatry: effort, rank, variance and alarm thresholds, in Lean 4

Models in [`lean/Anthro/Mind/`](../lean/Anthro/Mind/) (aggregator `Anthro.Mind`). The modules
cover low mood as a regulator of effort, submission after a lost contest as a stable
strategy, the effect of variable output under convex and concave payoffs, and an anxiety
threshold calibrated to a harsher environment than the one a person now lives in. All
concern people. Each model is stated with its assumptions and is deliberately stylised.
Every clinical reading is **THESIS** and is kept out of theorem statements.

Related work: §4 reuses the smoke-detector rule of `Anthro.Medicine.SmokeDetector`, which
reduces it to `Unification.Anthro.ErrorManagement` (see [`MEDICINE.md`](MEDICINE.md)). The
concave case in §3 is the one behind `Anthro.Commons.MultiplicativeLuck` (on the `commons`
line of work, not imported here), where log wealth spreads under multiplicative factors.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (22 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Classical results are labelled BRIDGE only where
the model is faithful to the source.

---

## 1. Low mood as a regulator of effort — `Anthro.Mind.LowMood`

Nesse 2000, *Is depression an adaptation?*, Archives of General Psychiatry 57, 14–20
[verify]; Klinger 1975, *Consequences of commitment to and disengagement from incentives*,
Psychological Review 82, 1–25 [verify].

**Model (DEFINITION).** A person chooses effort `e ≥ 0` toward a goal of value `V ≥ 0`.
Success has probability `q(e)`, concave on `[0, ∞)`, with derivative `q′(0)` at zero effort.
Effort costs `k` per unit; the payoff is `U(e) = V q(e) − k e`. An outside option is worth
`O ≥ 0`. A downward update of prospects multiplies the success function by `θ ≥ 0`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `U` | `V q(e) − k e` | DEFINITION | — |
| `tangent_bound` | Concave `q` on `[0, ∞)`, differentiable at 0: `q(e) ≤ q(0) + q′(0) e` for `e > 0` | PROVED (helper) | — |
| `effort_zero_optimal` | `V ≥ 0`, `V q′(0) ≤ k`: `U(e) ≤ U(0)` for every `e ≥ 0` | PROVED | — |
| `effort_zero_strict` | `V q′(0) < k`: `U(e) < U(0)` for every `e > 0` | PROVED | — |
| `disengage_after_update` | `q(0) = 0`, `O ≥ 0`, after the update `θ V q′(0) ≤ k`: `θ V q(e) − k e ≤ O` for every `e ≥ 0`, so taking the outside option is optimal | PROVED | — |
| `update_threshold_iff` | For `V q′(0) > 0`: `θ V q′(0) ≤ k` iff `θ ≤ k / (V q′(0))` | ILLUSTRATION | — |

Concavity does the work: it makes the slope at zero effort the best return any effort can
earn, so one comparison at `e = 0` settles the whole range.

THESIS (not proved): low mood is, in part, the felt form of this regulator. When the
prospects of a goal are revised below the threshold `k / (V q′(0))`, withdrawing effort and
turning to other options is the efficient response, and the lowered drive is how it is
carried out. Whether a given episode of depression is that response, an overshoot of it, or
something else is a clinical question the model does not settle.

---

## 2. Submission after defeat — `Anthro.Mind.SocialRank`

Price, Sloman, Gardner, Gilbert & Rohde 1994, *The social competition hypothesis of
depression*, British Journal of Psychiatry 164, 309–315 [verify]; Gilbert & Allan 1998,
*The role of defeat and entrapment (arrested flight) in depression: an exploration of an
evolutionary view*, Psychological Medicine 28, 585–598 [verify]; Maynard Smith & Price 1973,
*The logic of … conflict* [title abridged], Nature 246, 15–18 [verify], for the stability
criterion.

**Model (DEFINITION).** Two people contest a resource worth `V`. A first round picks a
provisional winner, each side with probability `1/2`. The provisional loser either
**submits** (`S`: a display that ends the contest at cost `c` to the loser; the winner takes
`V`) or **persists** (`P`: escalation, both pay `C`, each then wins with probability `1/2`).
The submission display cuts the loser's cost from `C` to `c`. Expected payoffs:
`E(S,S) = (V − c)/2`, `E(P,P) = V/2 − C`, `E(S,P) = (−c + V/2 − C)/2`,
`E(P,S) = (V + V/2 − C)/2`. Stability is Maynard Smith and Price's two-part condition.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Strat` | The two post-loss strategies, submit and persist | DEFINITION | — |
| `E` | The payoff table above | DEFINITION | — |
| `IsESS` | `E(t,s) < E(s,s)`, or equality and `E(t,t) < E(s,t)` | DEFINITION | Maynard Smith & Price 1973 |
| `gain_SS` | `E(S,S) − E(P,S) = (2(C − c) − V)/4` | PROVED | — |
| `gain_SP` | `E(S,P) − E(P,P) = (2(C − c) − V)/4` | PROVED | — |
| `submit_ess_iff` | Submission is stable iff `V < 2 (C − c)` | PROVED | — |
| `persist_ess_iff` | Persisting is stable iff `2 (C − c) < V` | PROVED | — |
| `exactly_one` | Off the boundary `V = 2 (C − c)`, exactly one of the two is stable | PROVED | — |

The two gains are equal, so the advantage of submitting does not depend on what the
opponent does: where it is stable, submission is in fact a dominant strategy. The condition
reads: submit when the escalation cost the display saves, `C − c`, exceeds half the prize.
On the boundary neither strategy is stable in the strict sense.

THESIS (not proved): the social-rank reading of depression, that some of its features
(lowered gaze, reduced assertion, withdrawal) are a submission display after a lost contest,
adaptive where further escalation would cost more than half of what is at stake. Gilbert's
entrapment idea fits the case where the display does not end the contest, so `c` is not
actually below `C`; the model does not cover that case.

---

## 3. Variance under convex and concave payoffs — `Anthro.Mind.Variance`

Jensen 1906, *Sur les fonctions convexes et les inégalités entre les valeurs moyennes*, Acta
Mathematica 30, 175–193 [verify]; Rothschild & Stiglitz 1970, *Increasing risk: I. A
definition*, Journal of Economic Theory 2, 225–243 [verify]; Nettle 2004, *Evolutionary
origins of depression: a review and reformulation*, Journal of Affective Disorders 81,
91–102 [verify].

**Model (DEFINITION).** A person's output on different occasions takes values `x i` with
probabilities `w i ≥ 0` summing to 1 (finite support). The payoff of output `x` is `φ(x)`. A
mean-preserving spread by factor `λ ≥ 1` replaces each outcome by `m + λ (x i − m)`, where `m`
is the mean. `cubic a x = a x² − x³/3` is convex for `x < a` and concave for `x > a`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `mean` | `∑ w i x i` | DEFINITION | — |
| `expPay` | `∑ w i φ(x i)` | DEFINITION | — |
| `spread` | `m + λ (x i − m)` | DEFINITION | — |
| `jensen_convex` | `φ` convex on a convex set holding the outcomes: `φ(m) ≤ E φ` | BRIDGE | Jensen 1906 |
| `jensen_concave` | `φ` concave: `E φ ≤ φ(m)` | BRIDGE | Jensen 1906 |
| `mean_spread` | The spread keeps the mean | PROVED (helper) | — |
| `spread_raises` | `φ` convex on a convex set holding the spread outcomes, `λ ≥ 1`: expected payoff weakly rises | PROVED | — |
| `spread_lowers` | `φ` concave, same conditions: expected payoff weakly falls | PROVED | — |
| `cubic` | `a x² − x³/3` | DEFINITION | — |
| `cubic_gain` | The two-point spread `m ± d` changes expected payoff by exactly `d² (a − m)` | PROVED | — |
| `cubic_crossover` | For `d ≠ 0`, the spread helps iff `m < a` and hurts iff `m > a` | PROVED | — |
| `spread_lowers_log` | Positive growth factors whose spread stays positive: a spread weakly lowers expected log growth | PROVED | — |

`spread_raises` uses only convexity, not differentiability: each original outcome is a
weighted average of its spread outcome and the mean, and Jensen is applied once to the
spread outcomes. For the S-shaped payoff the crossover is exactly the inflection point `a`
and does not depend on the size of the spread. `spread_lowers_log` is the concave case
behind multiplicative luck: where gains compound, variance costs growth.

THESIS (not proved): bipolar-type variability in energy and output can pay where returns are
winner-take-all (a convex region, such as creative or entrepreneurial ventures where only
exceptional output is rewarded) and cost where returns diminish or compound (a concave
region, such as relationships, health or savings, where a bad spell is hard to recover
from). The model says only which way a spread moves expected payoff on each kind of region;
it does not say that mood disorders are maintained by this trade-off.

---

## 4. Anxiety calibrated to a harsher environment — `Anthro.Mind.AnxietyCalibration`

Nesse 2005, *Natural selection and the regulation of defenses: a signal detection analysis
of the smoke detector principle*, Evolution and Human Behavior 26, 88–105 [verify]; Marks &
Nesse 1994, *Fear and fitness: an evolutionary analysis of anxiety disorders*, Ethology and
Sociobiology 15, 247–261 [verify].

**Model (DEFINITION).** An alarm costs `c > 0` when raised; an unanswered real threat costs
`L`. On a finite set of cues with weights `μ ≥ 0` and threat probabilities `p x`, the
optimal rule of `Anthro.Medicine.SmokeDetector` raises the alarm iff `p x ≥ c/L`. A person
calibrated where the loss was `L_old` now lives where it is `L_new`, with
`0 < L_new ≤ L_old`, and keeps the old rule.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Excess` | `c/L_old ≤ p < c/L_new`: the old rule alarms, the new optimum does not | DEFINITION | — |
| `threshold_strictAnti` | `c > 0`, `0 < L₁ < L₂`: `c/L₂ < c/L₁` (harsher, lower threshold) | ILLUSTRATION | — |
| `harsh_more_alarms` | `0 < c < L_new ≤ L_old`, `p ≤ 1`: the harsher optimum has weakly more false-alarm mass (an instance of `falseAlarm_mono`) | ILLUSTRATION | — |
| `excess_falseAlarm` | The old rule's false-alarm mass minus the new optimum's equals `∑ μ x (1 − p x)` over the cues in `Excess` | PROVED | — |
| `excess_cost` | In the new environment the old rule costs `∑ μ x (c − p x L_new)` more over the cues in `Excess`, and this is nonnegative | PROVED | — |

The excess sits entirely on the band of cues between the two thresholds. Each such cue adds
`1 − p x` of false-alarm mass and `c − p x L_new ≥ 0` of cost; elsewhere the two rules agree.
This combines the smoke-detector rule with mismatch: the rule was optimal where it was set.

THESIS (not proved): some anxiety disorders are an alarm threshold set for a more dangerous
past (early adversity, a war zone, an unsafe household) still running in a safer present.
The excess false alarms are the symptoms, and the excess cost measures what the old setting
now costs the person. Treatments that recalibrate the threshold, such as graded exposure,
would on this reading be lowering `L` in the person's model of the world.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `LowMood` | 5 | 1 |
| `SocialRank` | 5 | 3 |
| `Variance` | 8 | 4 |
| `AnxietyCalibration` | 4 | 1 |

Theorem counts include helper lemmas. Labels on the rows of this document: BRIDGE 2,
PROVED 15, PROVED (helper) 2, ILLUSTRATION 3, DEFINITION 9, plus four THESIS paragraphs.
