# Ritual in Lean 4: costly practice, credible display, believed monitoring, shared codes

Lean library: [`lean/Anthro/Ritual/`](../lean/Anthro/Ritual/), aggregator
[`lean/Anthro/Ritual.lean`](../lean/Anthro/Ritual.lean). Namespaces
`Unification.Anthro.Ritual.{CostlyRitual, CRED, BelievedMonitoring, RitualReach}`. Build with
`cd lean && lake build Anthro.Ritual`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Persons act: members and would-be members, persons who display a
belief and learners who watch them, rule-breakers and the officials who detect them. A religious
institution is never an agent here. Only the incentive structure is modelled; every reading
about religion is THESIS.

## Status legend

* **PROVED**: the Lean statement is the claim in the row, and the statement is new here.
* **PROVED-WEAKER**: a related exact statement is proved; the row says how it differs.
* **BRIDGE**: a classical result re-proved here, with its source.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.

---

## 1. Costly ritual as a commitment signal (`CostlyRitual.lean`)

R. Sosis and E. R. Bressler (2003), "Cooperation and commune longevity: a test of the costly
signaling theory of religion", *Cross-Cultural Research* 37(2):211–239,
doi 10.1177/1069397103037002003; W. Irons (2001), "Religion as a hard-to-fake sign of
commitment", in R. M. Nesse (ed.), *Evolution and the Capacity for Commitment*, Russell Sage
Foundation [verify]. Members receive cooperative benefit `B`; the ritual costs a committed
person `c_H` and an uncommitted one `c_L`, `c_H < c_L`. The two-type separation is the same
statement as `separating_iff` in `Anthro/Behaviour/HuntingSignal.lean`, restated here for ritual
(that module is not imported).

| Claim | Declaration | Status |
|---|---|---|
| Separation (committed join, uncommitted stay out) and its reverse | `Separates`, `ReverseSeparates` | DEFINITION |
| **Separation iff `c_H ≤ B ≤ c_L`** | `separation_iff` | BRIDGE (`separating_iff` in `Anthro/Behaviour/HuntingSignal.lean`; Spence-type separation) |
| With `c_H < c_L` the reverse sorting is impossible | `no_reverse_separation` | PROVED |
| Commitment as a continuum: a ritual of demand `r` costs person `i` `r·κ·(1-θ i)`; who stays; threshold `1 - B/(rκ)`; the stayers from a population; mean commitment | `Stays`, `threshold`, `stayers`, `mean` | DEFINITION |
| **Who stays**: person `i` stays iff `θ i ≥ 1 - B/(rκ)` (`κ, r > 0`) | `stays_iff` | PROVED |
| **Costlier ritual, higher threshold** (`B > 0`) | `threshold_strictMono` | PROVED |
| **A costlier ritual keeps a subset of the persons a cheaper one keeps** (`θ ≤ 1`) | `stayers_anti` | PROVED |
| Removing everyone below a cut-off from a set does not lower its mean | `mean_le_of_split` | PROVED |
| **Costlier ritual, more committed stayers on average** (both sets nonempty) | `mean_commitment_mono` | PROVED |
| `B = 1`, `κ = 2`: thresholds `1/2` at demand `1` and `7/8` at demand `4` | `witness` | ILLUSTRATION |
| Reading: communities that demand more of their members last longer, as Sosis and Bressler report for nineteenth-century communes | none | THESIS |

## 2. Credibility-enhancing displays (`CRED.lean`)

J. Henrich (2009), "The evolution of costly displays, cooperation and religion: credibility
enhancing displays and their implications for cultural evolution", *Evolution and Human
Behavior* 30(4):244–260, doi 10.1016/j.evolhumbehav.2009.03.005. Stylised two-belief model, not
Henrich's: holders of `A` display at cost `d ≥ 0`, holders of `W` state it in words. A model's
success is `1 - γd` (A) or `1` (W); a learner adopts `A` with probability `π + βd` if the display
is credible (`d > g`, where `g` is what a non-believer would gain from persuading, so a smaller
display could be faked) and `π` otherwise; `W` is adopted with probability `π`.

| Claim | Declaration | Status |
|---|---|---|
| Parameters, adoption probability, transmission rates `(1-γd)·adoptA` and `π` | `Params`, `adoptA`, `rateA`, `rateW` | DEFINITION |
| A display below the faking gain `g` carries no credibility | `adoptA` | NAMED PREMISE |
| **The CRED window** (`π, β, γ > 0`, `g ≥ 0`, `d ≥ 0`): `A` out-transmits `W` iff `g < d < 1/γ - π/β` | `rateA_gt_iff` | PROVED |
| **The window exists iff `g < 1/γ - π/β`** | `window_nonempty_iff` | PROVED |
| Replicator step `x' = x·r_A/(x·r_A + (1-x)·r_W)` | `step` | DEFINITION |
| Change in share: `x(1-x)(r_A - r_W)/(x r_A + (1-x) r_W)` | `replicator_step` | BRIDGE (discrete replicator dynamics, textbook [verify source]) |
| **Resisting invasion**: for positive rates the share of `A` rises at every interior `x` iff `r_A > r_W` | `resists_invasion_iff` | PROVED |
| **Beliefs backed by displays in the window resist invasion by words alone, and only those** | `cred_resists_iff` | PROVED |
| `π = 1/2`, `β = 1`, `γ = 1/2`, `g = 1/10`: window `(1/10, 3/2)`; `d = 1` lies in it | `witness` | ILLUSTRATION |
| Reading: religious beliefs backed by costly practice spread and persist where words alone would not; displays by those who teach matter most | none | THESIS |

## 3. Believed monitoring as cheap enforcement (`BelievedMonitoring.lean`)

In the spirit of D. D. P. Johnson and J. M. Bering (2006), "Hand of God, mind of man: punishment
and cognition in the evolution of cooperation", *Evolutionary Psychology* 4(1),
doi 10.1177/147470490600400119. Deterrence: G. S. Becker (1968), "Crime and punishment: an
economic approach", *Journal of Political Economy* 76(2):169–217, doi 10.1086/259394. A person
can take a gain `G` by breaking a rule; officials detect with probability `p` and sanction `f`;
the person also believes in detection with probability `p_b` on top of that, with the same
sanction. The internal-cost form links to `Comply` in `Anthro/Culture/Internalisation.lean`
(not imported here).

| Claim | Declaration | Status |
|---|---|---|
| Compliance: `G ≤ (p + p_b)·f` | `Comply` | DEFINITION |
| A believed detection carries the same sanction as official detection | `Comply` | NAMED PREMISE |
| **Compliance iff `p ≥ G/f - p_b`** (`f > 0`) | `comply_iff` | PROVED |
| With `p_b = 0`: Becker's deterrence condition `G ≤ p·f` | `becker` | BRIDGE (Becker 1968) |
| **One-for-one substitution**: moving `δ` of detection probability from officials to belief leaves compliance unchanged | `substitution` | PROVED |
| Least paid detection `max 0 (G/f - p_b)` | `minPaid` | DEFINITION |
| **It is the least non-negative paid detection that secures compliance** | `minPaid_least` | PROVED |
| **Belief alone suffices** when `p_b·f ≥ G` | `belief_alone` | PROVED |
| **The saving from belief**: at cost `m` per unit of paid detection, exactly `m·min(p_b, G/f)` (`G ≥ 0`) | `monitoring_saving` | PROVED |
| **Belief as an internal cost**: compliance iff `G - p_b·f ≤ p·f`, the form of `Comply` in `Anthro/Culture/Internalisation.lean` with internal cost `p_b·f` | `belief_as_internal_cost` | PROVED |
| Reading: belief in watching gods lowers the cost of enforcing cooperation among strangers | none | THESIS |

## 4. Shared ritual as a code that reaches strangers (`RitualReach.lean`)

A person has budget `T`; a personal tie costs `τ > 0` and reaches one person; learning a shared
ritual code costs `σ` once and reaches each of the `N` persons who also know it. This restates,
for ritual, the tie-versus-code comparison of `Anthro/Codes/CodeSubstitution.lean` (not imported
here).

| Claim | Declaration | Status |
|---|---|---|
| Cost and reach of a plan (`t` ties, code or not) | `cost`, `reach` | DEFINITION |
| **Ties alone: `t` ties fit iff `t ≤ ⌊T/τ⌋`** (`T ≥ 0`) | `ties_feasible_iff` | PROVED |
| **Reach by ties is bounded by the budget**, whatever the group size | `ties_reach_le` | PROVED |
| Best reach with the code, `⌊(T-σ)/τ⌋ + N` | `codeReach` | DEFINITION |
| **It is attained** (`σ ≤ T`) **and is the best** | `code_reach_attained`, `code_reach_le` | PROVED |
| Reach through the code is unbounded in the group size | `code_reach_unbounded` | PROVED |
| **Once `N > ⌊T/τ⌋`, some feasible plan with the code reaches more persons than any feasible set of ties** (`σ ≤ T`) | `code_beats_ties` | PROVED |
| The Big Gods reading (A. Norenzayan 2013, *Big Gods: How Religion Transformed Cooperation and Conflict*, Princeton University Press): shared rites and moralising beliefs let large anonymous groups cooperate | none | THESIS |

---

## Label counts

PROVED 21 · BRIDGE 3 · NAMED PREMISE 2 · DEFINITION 8 · ILLUSTRATION 2 · THESIS 4 (rows, not declarations).
