# Culture: codes need a population to sustain them, in Lean 4

Stylised models in [`lean/Anthro/Culture/`](../lean/Anthro/Culture/) (aggregator
`Anthro.Culture`). A code — a skill, a toolkit, a set of norms — exists only while enough
people carry it. The four modules cover population size and skill (the Tasmania effect), a
cumulative code that loses components, ethnic markers as coordination codes, and internalised
norms against external sanctions. Each model is stated with its assumptions. Interpretations
of human history are **THESIS** and are kept out of theorem statements.

Related work: [`CODES.md`](CODES.md) (codes substitute for personal ties; this branch is cut
from `codes`); the conformist recursion of `Anthro.Behaviour.Conformist`
([`BEHAVIOUR.md`](BEHAVIOUR.md)), reused in §3; the monitored commons of
`Anthro.Commons.Ostrom` on the `commons` branch, whose notation §4 follows but does not import.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (29 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**.

---

## 1. The Tasmania effect — `Anthro.Culture.Tasmania`

Henrich 2004, *Demography and cultural evolution: how adaptive cultural processes can produce
maladaptive losses — the Tasmanian case*, American Antiquity 69, 197–214 [verify].

Model (DEFINITION): `N` learners each copy the most skilled member of the previous generation,
of skill `z_h`. A learner's skill is `z_h − α + ε`, with `ε` Gumbel-distributed with location
`0` and scale `β > 0`, independently across learners. The new top skill is the maximum of the
`N` draws. The Gumbel distribution function is `G_{μ,β}(x) = exp(−exp(−(x − μ)/β))`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `gumbelCDF`, `deltaZ`, `nstar` | Gumbel distribution function; expected change in top skill; critical size `N* = exp(α/β − γ)` | DEFINITION | Henrich 2004 [verify] |
| `gumbel_max_cdf` | For `β > 0` and `N ≥ 1`, the maximum of `N` independent `Gumbel(μ, β)` draws is `Gumbel(μ + β log N, β)`: `G_{μ,β}(x)^N = G_{μ+β log N, β}(x)` | BRIDGE | extreme-value theory (Gumbel 1958 [verify]) |
| `gumbelMean` | `μ + βγ`, `γ` the Euler–Mascheroni constant. That this is the mean of `Gumbel(μ, β)` is a standard fact not proved here; no proof uses it | DEFINITION | — |
| `deltaZ_eq` | Unfolding the definition: `Δz = −α + β(γ + log N)` | DEFINITION | Henrich 2004 [verify] |
| `deltaZ_pos_iff` | For `β > 0`, `N ≥ 1`: `Δz > 0` (skill rises) iff `N > N*` | PROVED | Henrich 2004 [verify] |
| `deltaZ_neg_iff` | For `β > 0`, `N ≥ 1`: `Δz < 0` (skill declines) iff `N < N*` | PROVED | Henrich 2004 [verify] |
| `deltaZ_strictMono` | For `β > 0`: a larger population strictly raises `Δz` | PROVED | — |
| `nstar_strictMono` | `N*` rises strictly with the difficulty ratio `α/β` | PROVED | — |
| `nstar_add` | For `β > 0`: raising `α/β` by `d` multiplies `N*` by `e^d` (harder skills need exponentially larger populations) | PROVED | — |

The extreme-value step is proved in full: the maximum of the draws is again Gumbel, shifted by
`β log N`. The theorems about `Δz` are proved about the defined quantity. Reading `Δz` as the
expected change in top skill also needs the Gumbel mean `μ + βγ`, which is not proved here.

THESIS (not proved): Henrich's reading that the loss of complex technologies in Tasmania after
its separation from mainland Australia followed from the smaller connected population.

## 2. A cumulative code with loss — `Anthro.Culture.Ratchet`

Model (DEFINITION): a code has `K` components, each held or lost independently. A learner has
`n` teachers, each passing a held component on with probability `s ∈ (0, 1)`, so retention is
`ρ(n) = 1 − (1 − s)^n`.

* Model A: a lost component is re-invented with probability `μ` per generation; the holding
  probability follows `p_{t+1} = ρ p_t + μ(1 − p_t)`.
* Model B (cumulative): new components are built on held ones at rate `λ ∈ (0, 1)`; the
  expected repertoire follows `x_{t+1} = (ρ(n) + λ) x_t`, below any upper limit.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `retention`, `stepA`, `trajA`, `pstar`, `trajB` | Retention, Model A update and trajectory, stationary holding probability `μ/(1 − ρ + μ)`, Model B trajectory | DEFINITION | — |
| `stationary_fixed` | `p*` is a fixed point of Model A (`1 − ρ + μ ≠ 0`) | PROVED | — |
| `stationary_eq` | The stationary expected repertoire with `n` teachers is `Kμ/(μ + (1 − s)^n)` | ILLUSTRATION | — |
| `trajA_eq` | `p_t − p* = (ρ − μ)^t (p₀ − p*)` | PROVED | — |
| `holding_tendsto` | If `abs(ρ − μ) < 1`, `p_t → p*` from any start | PROVED | — |
| `retention_strictMono` | For `0 < s < 1`, retention rises strictly with the number of teachers | PROVED | — |
| `repertoire_strictMono` | For `K > 0`, `μ > 0`, `0 < s < 1`, the stationary repertoire rises strictly with the number of teachers | PROVED | — |
| `no_invention_collapse` | Without re-invention (`μ = 0`) and `0 ≤ ρ < 1`, Model A tends to `0` | PROVED | — |
| `cumulative_collapse_iff` | Model B with factor `a ≥ 0` and a positive start: the repertoire tends to `0` iff `a < 1` | PROVED | — |
| `cumulative_grows` | Model B with `a > 1`: it grows without bound | PROVED | — |
| `threshold_iff` | `ρ(n) + λ < 1` iff `λ < (1 − s)^n` | ILLUSTRATION | — |
| `threshold_n_iff` | For `0 < s < 1`, `λ > 0`: `λ < (1 − s)^n` iff `n < log λ / log(1 − s)` | PROVED | — |

So the exact collapse threshold is `n* = log λ / log(1 − s)`: with fewer teachers per learner
(`n < n*`) a cumulative code tends to `0`; at `n = n*` it stays at its start; with more
(`n > n*`) a positive repertoire grows without bound in the model. In Model A, when `|ρ − μ| < 1`, the holding
probability converges to `p*` and the expected repertoire to `Kμ/(μ + (1 − s)^n)`, which is
positive when `K > 0` and `μ > 0`.

## 3. Ethnic markers as coordination codes — `Anthro.Culture.Markers`

McElreath, Boyd & Richerson 2003, *Shared norms and the evolution of ethnic markers*, Current
Anthropology 44, 122–130 [verify]. The model here is a stylised version, not theirs.

Model (DEFINITION): an interaction pays `b > 0` when the partners' norms match and `0`
otherwise. A neutral marker costs `c ≥ 0` and affects payoffs only through partner choice.
Without it, a partner matches with probability `p₀`; with it, a person interacts with others
bearing the same marker, of whom the share `x` (the marker–norm association) shares their
norm. Among marker bearers, holders of the associated norm earn `b x` and the others
`b(1 − x)`; norms are switched by payoff-biased imitation at rate `k`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `withMarker`, `withoutMarker`, `assort` | Payoffs `b x − c` and `b p₀`; one generation of norm switching among marker bearers | DEFINITION | — |
| `marker_favoured_iff` | The marker pays strictly more iff `b(x − p₀) > c` | ILLUSTRATION | — |
| `uncorrelated_never` | With `b ≥ 0` and `c > 0`, a marker with association no better than chance (`x ≤ p₀`) is never favoured | PROVED | — |
| `assortment_step` | The association update is the conformist recursion with strength `D = k b` | ILLUSTRATION | — |
| `association_reinforces` | For `0 < k b ≤ 1`: an association in `(1/2, 1]` rises monotonically to `1`; one in `[0, 1/2)` falls to `0` | PROVED | — |
| `eventually_favoured` | If `b(1 − p₀) > c`, `0 < k b ≤ 1` and the association starts in `(1/2, 1]`, the marker is favoured from some generation on | PROVED | — |

The exact condition is `b(x − p₀) > c`. Because assortment drives `x` toward `1`, the condition
that matters in the long run is `b(1 − p₀) > c`: the gain from always meeting a norm-matched
partner, over chance matching, must exceed the marker's cost.

THESIS (not proved): that ethnic markers in human societies arose and persist because they
let people find partners who share their coordination norms.

## 4. Internalised norms and external sanctions — `Anthro.Culture.Internalisation`

Gintis 2003, *The hitchhiker's guide to altruism: gene–culture coevolution, and the
internalization of norms*, J. Theor. Biol. 220, 407–418 [verify]; E. Ostrom 1990, *Governing
the Commons*.

Model (DEFINITION): breaking the rule gains at most `G > 0`. A violation is detected with
probability `μ`; a rule-keeper is wrongly flagged with probability `ε`, `0 ≤ ε < μ`; detection
brings sanction `s ≥ 0`. A rule-keeper takes part only if expected false sanctions are at most
`B ≥ 0`. A person who has internalised the norm bears a private cost `h ≥ 0` on breaking it,
detected or not. With `h = 0` the conditions below are the external-only conditions of the
commons branch's Ostrom model.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Comply`, `Workable` | Keeping the rule is a best reply (`G − h ≤ (μ − ε)s`); the regime deters and keeps rule-keepers taking part (`ε s ≤ B`) | DEFINITION | Ostrom 1990 (setting) |
| `internal_alone` | If `G ≤ h`, the rule is kept with no sanction, at any monitoring | PROVED | — |
| `min_monitoring_iff` | With `s > 0`, the rule is kept iff `μ ≥ ε + (G − h)/s` | PROVED | — |
| `monitoring_saving` | Internalisation lowers the monitoring threshold by exactly `h/s` | ILLUSTRATION | — |
| `window_iff` | For `0 < ε < μ`, the workable sanctions are exactly those with `0 ≤ s` and `(G − h)/(μ − ε) ≤ s ≤ B/ε` | PROVED | — |
| `regime_exists_iff` | For `0 < ε < μ` and `h ≤ G`: a workable sanction exists iff `ε(G − h) ≤ (μ − ε)B` | PROVED | — |
| `internalisation_rescues` | For `0 < ε < μ`, `0 ≤ G`: if `(μ − ε)B < εG` (external sanctions alone cannot work) and `G − (μ − ε)B/ε ≤ h ≤ G`, a workable regime exists with internalisation and none without it | PROVED | — |

The exact trade-off against the Ostrom window: internalisation moves the lower end of the
sanction window down by `h/(μ − ε)` and leaves the upper end `B/ε` fixed, so it rescues
exactly those regimes with `G − (μ − ε)B/ε ≤ h`. At a fixed sanction it saves `h/s` of
monitoring.

THESIS (not proved): that societies sustain cooperation at monitoring levels too low for
sanctions alone because most members have internalised the relevant norms.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `Tasmania` | 7 | 4 |
| `Ratchet` | 11 | 5 |
| `Markers` | 5 | 3 |
| `Internalisation` | 6 | 2 |

Labels on the rows of this document: PROVED 22, ILLUSTRATION 5, BRIDGE 1, DEFINITION 6,
plus four THESIS paragraphs.
