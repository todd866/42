# Evolutionary psychiatry: effort, rank, variance and alarm thresholds, in Lean 4

Models in [`lean/Anthro/Mind/`](../lean/Anthro/Mind/) (aggregator `Anthro.Mind`). The modules
cover low mood as a regulator of effort, submission after a lost contest as a stable
strategy, the effect of variable output under convex and concave payoffs, and an anxiety
threshold calibrated to a harsher environment than the one a person now lives in. All
concern people. Each model is stated with its assumptions and is deliberately stylised.
Every clinical reading is **THESIS** and is kept out of theorem statements.

Related work: §4 reuses the smoke-detector rule of `Anthro.Medicine.SmokeDetector`, which
reduces it to `Unification.Anthro.ErrorManagement` (see [`MEDICINE.md`](MEDICINE.md)). A related
library module, not imported here, is `Anthro.Commons.MultiplicativeLuck`
(`lean/Anthro/Commons/MultiplicativeLuck.lean`, `log_wealth_variance`), where the variance of
log wealth grows linearly in time under independent multiplicative factors; §3's
`spread_lowers_log` is the companion fact that a spread in growth factors weakly lowers expected
log growth.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (27 theorems checked with `#print axioms`). Citations marked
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
| `effort_pays` | `q` differentiable at 0, `V q′(0) > k`: some `e > 0` has `U(e) > U(0)` | PROVED | — |
| `zero_optimal_iff` | `V ≥ 0`, `q` concave: zero effort is optimal on `[0, ∞)` iff `V q′(0) ≤ k` | PROVED | — |
| `update_disengages` | `V, θ, k ≥ 0`, effort paid before (`V q′(0) > k`): it did pay, and after the update (value-weighted success `θ V q`) zero effort is optimal iff `θ ≤ k / (V q′(0))` | PROVED | — |
| `disengage_after_update` | `q(0) = 0`, `O ≥ 0`, after the update `θ V q′(0) ≤ k`: `θ V q(e) − k e ≤ O` for every `e ≥ 0`, so taking the outside option is optimal | PROVED | — |
| `update_threshold_iff` | For `V q′(0) > 0`: `θ V q′(0) ≤ k` iff `θ ≤ k / (V q′(0))` | ILLUSTRATION | — |

Concavity does the work: it makes the slope at zero effort the best return any effort can
earn, so one comparison at `e = 0` settles the whole range. `update_disengages` is the
before-and-after statement: engaged before, and disengaged after exactly when the downgrade
`θ` is at or below `k / (V q′(0))`. `disengage_after_update` adds an outside option.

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
**displays** submission or **persists**. Persisting means escalation: both pay `C`, and each
then wins with probability `1/2`. After a display the provisional winner either **respects**
it (takes `V`; the loser pays the display cost `c`) or **attacks** anyway (takes `V`, gains a
further `g`, pays `a`; the loser pays `c` plus an injury `H`). A strategy is a pair: the move
as loser and the move as winner. The payoff of `s` against `s′` averages the two roles.
Stability is Maynard Smith and Price's two-part condition, tested against pure mutants only.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `LoserMove` | Display or persist | DEFINITION | — |
| `WinnerMove` | Respect or attack a display | DEFINITION | — |
| `Strat` | A (loser move, winner move) pair | DEFINITION | — |
| `Params` | `V, C, c, g, a, H` | DEFINITION | — |
| `win` | Winner's payoff: `V/2 − C` against a persister; `V` if respecting a display; `V + g − a` if attacking one | DEFINITION | — |
| `lose` | Loser's payoff: `V/2 − C` if persisting; `−c` if the display is respected; `−c − H` if attacked | DEFINITION | — |
| `E` | `(win + lose)/2` over the two roles | DEFINITION | — |
| `StrictNash` | Every other pure strategy does strictly worse against `s` | DEFINITION | — |
| `IsESS` | Against every other pure `t`: `E(t,s) < E(s,s)`, or equality and `E(t,t) < E(s,t)` | DEFINITION | Maynard Smith & Price 1973 |
| `StrictNash.isESS` | Strict Nash implies stable | PROVED (helper) | — |
| `strictNash_DR_iff` | Display-and-respect is strict Nash iff `g < a` and `V < 2 (C − c)` | PROVED | — |
| `DR_isESS` | Under those conditions display-and-respect is stable | PROVED | — |
| `DR_not_ESS_of_attack_pays` | `a < g`: display-and-respect is not stable (attackers invade) | PROVED | — |
| `DR_not_ESS_of_cheap_fight` | `2 (C − c) < V`: display-and-respect is not stable (persisters invade) | PROVED | — |
| `strictNash_DA_iff` | Display-and-attack is strict Nash iff `a < g` and `V < 2 (C − c − H)` | PROVED | — |
| `persist_not_ESS` | No strategy that persists after a loss is stable | PROVED | — |

The two conditions for display-and-respect are one for each role: as winner, attacking a
displayer must not pay (`g < a`); as loser, the escalation cost the display saves, `C − c`,
must exceed half the prize. Where attacks pay, displaying can still be stable, but only if
the injury `H` it invites is small (`strictNash_DA_iff`). Persisting is never stable here,
because against a persister the winner's move has no effect, so a mutant differing only in
that move is never driven out. The analysis covers pure mutants only.

THESIS (not proved): the social-rank reading of depression, that some of its features
(lowered gaze, reduced assertion, withdrawal) are a submission display after a lost contest,
adaptive where further escalation would cost more than half of what is at stake. Gilbert's
entrapment idea corresponds to the case where displays are not respected (`a < g`) and
flight is unavailable: displaying then costs `c + H`, and `strictNash_DA_iff` gives the
narrow conditions under which it still pays.

---

## 3. Variance under convex and concave payoffs — `Anthro.Mind.Variance`

Jensen 1906, *Sur les fonctions convexes et les inégalités entre les valeurs moyennes*, Acta
Mathematica 30, 175–193 [verify]; Rothschild & Stiglitz 1970, *Increasing risk: I. A
definition*, Journal of Economic Theory 2, 225–243 [verify]; Nettle 2001, *Strong
imagination: madness, creativity and human nature*, Oxford University Press [verify];
Jamison 1993, *Touched with fire: manic-depressive illness and the artistic temperament*,
Free Press [verify].

**Model (DEFINITION).** A person's output on different occasions takes values `x i` with
probabilities `w i ≥ 0` summing to 1 (finite support). The payoff of output `x` is `φ(x)`. A
mean-preserving spread by factor `λ ≥ 1` replaces each outcome by `m + λ (x i − m)`, where `m`
is the mean. The example payoff is `cubic a x = a x² − x³/3`.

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
spread outcomes. For the cubic payoff the proved sign change of the two-point spread is at
`m = a` and does not depend on the size of the spread; no convexity or inflection lemma for
`cubic` is proved here. `spread_lowers_log` is the concave case for compounding growth: where
gains compound, a spread weakly lowers expected log growth.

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
| `LowMood` | 8 | 1 |
| `SocialRank` | 7 | 9 |
| `Variance` | 8 | 4 |
| `AnxietyCalibration` | 4 | 1 |

Theorem counts include helper lemmas. Labels on the rows of this document: BRIDGE 2,
PROVED 19, PROVED (helper) 3, ILLUSTRATION 3, DEFINITION 15, plus four THESIS paragraphs.

---

## Where this runs counter to the program's ontology

The source frameworks reduce a person's mind to a few scalars and a few discrete moves. The
theorems hold for those reductions and say nothing beyond them.

* **Low mood** is modelled as one effort level against one success function. A mood state
  reorganises many goals, appraisals and bodily rhythms at once; it is not a dial on a single
  scalar. What the model gets right: under concave returns, one comparison at zero effort
  settles whether any effort pays, so withdrawal can be the efficient response to a downgrade.
* **Social rank** is a two-person game with pure strategies, two roles and a single round,
  tested against pure mutants. Rank among people is negotiated in many overlapping
  relationships at once, with histories, and is not a fixed strategy program. What the game
  gets right: a display after defeat can be stable when escalation costs more than half the
  prize and attacks on a displayer do not pay.
* **Variance** treats a person's variable output as draws from a fixed distribution around a
  mean. Fluctuation in energy and output is part of how a person works, not a disturbance
  around a true level. What the model gets right: whether variability helps or hurts depends
  on the shape of the payoff.
* **Anxiety calibration** inherits the smoke detector's fixed posterior per cue and a single
  loss `L`. What it gets right: a threshold set for a harsher environment produces a definite,
  computable excess of false alarms in a safer one.

None of these points is formalised here.
