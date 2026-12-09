# Legibility, lineages, exit and redistribution in Lean 4

Lean library: [`lean/Anthro/Legibility/`](../lean/Anthro/Legibility/), aggregator
[`lean/Anthro/Legibility.lean`](../lean/Anthro/Legibility.lean). Namespaces
`Unification.Anthro.Legibility.{TaxCode, Segmentary, ExitVoice, BigMan}`. Build with
`cd lean && lake build Anthro.Legibility`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. A state is never an agent. The actors are persons: producers, the
officials who keep a register, a quarrelling pair and their kin, members who stay, protest or
leave, households and the person who redistributes their harvests.

The common thread: what a person can tax, mobilise or control is limited by the code through
which the people involved are seen. A register that records some coordinates of activity sees
those and nothing else; a genealogy decides who counts as kin in a quarrel.

## Status legend

* **PROVED**: the Lean statement is the claim in the row, and the statement is new here.
* **PROVED-WEAKER**: a related exact statement is proved; the row says how it differs from the
  claim as first posed.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.

---

## 1. A register sees only what it records (`TaxCode.lean`)

J. C. Scott (1998), *Seeing Like a State: How Certain Schemes to Improve the Human Condition Have
Failed*, Yale University Press (digital edition doi 10.12987/9780300128789). Stylised model, not
Scott's: a producer's output is a vector over `d` coordinates (crops, herds, trades, plots), with
`s i ≥ 0` in coordinate `i`. The register (a cadastre, a census category, a list of names)
records the coordinates in `M`, and tax at rate `τ` falls only on output that stays in them.
Moving a unit from a recorded coordinate `i` into an unrecorded one costs the producer `κ i`
(re-tooling, hiding, travel) and does not change output. On a tie (`τ = κ i`) the producer is
taken not to move.

| Claim | Declaration | Status |
|---|---|---|
| Income from a recorded coordinate when a fraction `θ` is moved out: `(1-θ)s(1-τ) + θs(1-κ)` | `coordIncome` | DEFINITION |
| Measured base after the response, base before, revenue `τ·base`, output by coordinate after the response (moved output lands in `j₀`) | `kept`, `measuredBase`, `baseBefore`, `revenue`, `after` | DEFINITION |
| **Exact shifting threshold** (`s > 0`): moving everything beats keeping everything iff `τ > κ`; for `τ > κ` every `θ < 1` is strictly worse than `θ = 1`, for `τ < κ` every `θ > 0` is strictly worse than `θ = 0` | `shift_iff` | PROVED |
| **The response is a best response**: for `s ≥ 0` the fraction `if κ < τ then 1 else 0` maximises `coordIncome` over `θ ∈ [0,1]`; `kept` is the output it leaves in place | `best_response`, `kept_eq_best` | PROVED |
| The sum of `kept` over `M` is at most the base before (`s ≥ 0`). A fact about `∑ kept` only: it does not mention where moved output goes, and holds even when `M` is every coordinate | `measuredBase_le` | PROVED |
| ... strictly iff some recorded coordinate with positive output has `κ i < τ` (again about `∑ kept` only) | `measuredBase_lt_iff` | PROVED |
| **Total output is unchanged** by the response (an accounting identity: output is moved, not destroyed) | `totalOutput_after` | PROVED |
| When the moved output lands in an unrecorded coordinate `j₀ ∉ M`, what the register records after the response is exactly the measured base | `recorded_after` | PROVED |
| **What the register records falls** (`j₀ ∉ M`, `s ≥ 0`): the output recorded in `M` after the response is below the base before iff some recorded coordinate with positive output has `κ i < τ` | `recorded_after_lt_iff` | PROVED |
| **Adding a coordinate `j ∉ M` to the register** (a new survey) raises revenue by exactly `τ·s j` if `κ j ≥ τ` and by nothing if `κ j < τ`; for `τ > 0` revenue rises iff `s j > 0` and `κ j ≥ τ`. The claim as first posed was "iff the coordinate's share exceeds the reallocation margin"; what holds exactly in this model is a pair of conditions (positive output, and a non-negative margin `κ j - τ` for moving it out again), not a comparison of share with margin | `add_coordinate_revenue` | PROVED-WEAKER |
| Reading: officials who simplify what they record (fixed surnames, freehold cadastres, standard measures) make activity taxable and also push activity into what the register cannot see; schemes built on the simplified picture fail where the unrecorded coordinates carry the working life of the place | none | THESIS |

So when moved output goes to a coordinate the register does not record (`j₀ ∉ M`), the
register shows a falling base (`recorded_after_lt_iff`) while total output is unchanged
(`totalOutput_after`): the fall is in what the code sees, not in what people produce.

## 2. Segmentary opposition (`Segmentary.lean`)

E. E. Evans-Pritchard (1940), *The Nuer: A Description of the Modes of Livelihood and Political
Institutions of a Nilotic People*, Oxford: Clarendon Press. M. D. Sahlins (1961), "The segmentary
lineage: an organization of predatory expansion", *American Anthropologist* 63(2):322–345,
doi 10.1525/aa.1961.63.2.02a00050. In a quarrel, each person sides with the party who belongs to
the same segment, at the level just below the two parties' closest shared ancestor; everyone
outside the shared segment stays out.

| Claim | Declaration | Status |
|---|---|---|
| A lineage: each person's ancestor `k` generations up, nested (sharing the `k`-th ancestor implies sharing every older one) | `Lineage` | DEFINITION |
| The level-`k` segment of `x`: persons sharing `x`'s `k`-th ancestor | `group`, `mem_group`, `self_mem_group` | DEFINITION |
| Agreement at one level persists at every higher level | `anc_eq_of_le` | PROVED |
| **Segments are non-decreasing in the level of the shared ancestor** (as sets and in size) | `group_mono`, `card_group_mono` | PROVED |
| **Closest shared ancestor**: if `x`, `y` differ at level `j` and agree at `j+1`, they agree at level `k` iff `k ≥ j+1` | `split_level_iff` | PROVED |
| In their quarrel the two sides, the level-`j` segments of `x` and of `y`, are disjoint | `sides_disjoint` | PROVED |
| Both sides lie inside the shared level-`(j+1)` segment; nobody outside it joins | `sides_subset` | PROVED |
| **Exact alliance size**: the persons mobilised number `#(group L j x) + #(group L j y)`, at most the shared segment | `alliance_card` | PROVED |
| Uniform tree: `D` generations, `b` children per node; a person is an address of branches | `uniform` | DEFINITION |
| **Segment sizes**: the level-`k` segment has exactly `b^k` persons (`k ≤ D`) | `card_uniform_group` | PROVED |
| **A quarrel in the uniform tree**: closest shared ancestor `j+1` generations up gives `b^j` persons on each side, including the principal, `2·b^j` in all | `uniform_quarrel` | PROVED |
| **Segment size strictly increases with the level**: for `b ≥ 2` and `k < l ≤ D`, the level-`l` segment is strictly larger than the level-`k` segment (`b^k < b^l`) | `uniform_coalition_strictMono` | PROVED |
| At the apex (`k = D`) the segment is the whole tribe. Which segment a person raises in a given quarrel is `alliance_card` (the level-`j` segment, for a closest shared ancestor `j+1` generations up); the apex is the segment against an outsider to the lineage | `uniform_apex` | PROVED |
| The split hypotheses are satisfiable (`b ≥ 2`, `D ≥ 1`) | `uniform_split_exists` | ILLUSTRATION |
| Sahlins's reading: the larger the shared ancestry invoked, the larger the force a person can raise against those outside the lineage, so segmentary organisation suits predatory expansion against non-lineage neighbours | none | THESIS |

## 3. Exit, voice and loyalty (`ExitVoice.lean`)

A. O. Hirschman (1970), *Exit, Voice, and Loyalty: Responses to Decline in Firms, Organizations,
and States*, Cambridge, MA: Harvard University Press. Stylised payoffs, ours not Hirschman's: a
member facing a quality decline `δ` gets `λ - δ` by staying silent (`λ` is a loyalty premium for
remaining a member), `λ - c - (1-π)δ` by voice (cost `c`, success probability `π`, stays a
member) and `-e` by exit (cost `e`, pre-decline quality recovered elsewhere).

| Claim | Declaration | Status |
|---|---|---|
| Parameters, payoffs, and "strictly best" for each option | `Params`, `uStay`, `uVoice`, `uExit`, `StayBest`, `VoiceBest`, `ExitBest` | DEFINITION |
| **Stay region**: `π·δ < c` and `δ < e + λ` | `stay_best_iff` | PROVED |
| **Voice region**: `c < π·δ` and `c + (1-π)δ < e + λ` | `voice_best_iff` | PROVED |
| **Exit region**: `e + λ < δ` and `e + λ < c + (1-π)δ` | `exit_best_iff` | PROVED |
| Exit threshold `max (e+λ) ((e+λ-c)/(1-π))` | `exitThreshold` | DEFINITION |
| **Exact exit threshold** (`π < 1`): exit is strictly best iff `δ` exceeds it | `exit_best_iff_threshold` | PROVED |
| **Loyalty delays exit**: a larger loyalty premium strictly raises the threshold | `exitThreshold_strictMono_loyalty` | PROVED |
| A higher exit cost strictly raises the threshold | `exitThreshold_strictMono_cost` | PROVED |
| **A higher exit cost expands voice**: voice strictly best at `e` stays so at any `e' ≥ e` | `voice_best_mono_exitCost` | PROVED |
| ... and shrinks exit: exit strictly best at `e' ≥ e` was so at `e` | `exit_best_anti_exitCost` | PROVED |
| **The voice window** (`0 < π < 1`): voice is strictly best iff `c/π < δ < (e+λ-c)/(1-π)` | `voice_best_iff_window` | PROVED |
| **When voice is ever used** (`0 < π < 1`): some decline makes voice strictly best iff `c < π(e + λ)` | `voice_window_nonempty_iff` | PROVED |
| **Circumscription closes exit**: if `e ≥ δ - λ`, exit is not strictly best (a corollary of the exit region) | `circumscribed_no_exit` | PROVED |
| ... and with voice futile (`π·δ < c`) and `e > δ - λ`, staying silent is strictly best | `circumscribed_stays` | PROVED |
| Voice best at exit cost 1; the same member exits at exit cost 0 | `witness` | ILLUSTRATION |
| Link to Carneiro (1970), "A theory of the origin of the state", *Science* 169(3947):733–738, doi 10.1126/science.169.3947.733 (see `docs/STATES.md`, §2): environmental and social circumscription is a high exit cost `e`. Where protest against the person who takes tribute seldom succeeds (small `π`), high `e` leaves staying and paying as the best option | none | THESIS |

## 4. Redistributive chiefdoms (`BigMan.lean`)

M. D. Sahlins (1963), "Poor man, rich man, big-man, chief: political types in Melanesia and
Polynesia", *Comparative Studies in Society and History* 5(3):285–303,
doi 10.1017/S0010417500001729. A central person collects the harvests of `n` households, keeps a
share `s`, and hands the rest back equally: each household receives `(1-s)(X₁ + ⋯ + Xₙ)/n`.
Nothing is imported from `Anthro/Commons/`; the variance computation follows the same pattern as
`log_wealth_variance` in `Anthro/Commons/MultiplicativeLuck.lean`.

| Claim | Declaration | Status |
|---|---|---|
| A household's payout under redistribution | `payout` | DEFINITION |
| **Mean of the payout**: `n > 0` harvests in `L²`, each of mean `μ`, give mean `(1-s)μ` (proved from linearity of the integral) | `pooled_mean` | PROVED |
| **Variance of the payout**: `n > 0` harvests in `L²`, pairwise independent (`IndepFun`), each of variance `σ²`, give `(1-s)²σ²/n` (proved from the variance of a sum of pairwise independent variables) | `pooled_variance` | PROVED |
| Households rank incomes by `mean - (ρ/2)·variance` (exact for constant absolute risk aversion with normal incomes; second order otherwise) | `certEquiv` | NAMED PREMISE |
| Preferred to autarky: the payout's certainty equivalent beats the own harvest's | `Preferred` | DEFINITION |
| Preferred, in terms of the moments: `s·μ < (ρ/2)·σ²·(1 - (1-s)²/n)` | `redistribution_preferred_iff` | CONDITIONAL (on `certEquiv`) |
| **When a redistributor is worth his share, over the harvests themselves**: for harvests in `L²`, pairwise independent, each of mean `μ` and variance `σ²`, a household's own harvest has a lower certainty equivalent than its payout iff `s·μ < (ρ/2)·σ²·(1 - (1-s)²/n)`: the value of the variance removed exceeds the mean income kept | `harvest_preferred_iff` | CONDITIONAL (on `certEquiv`) |
| **Without concavity, never**: with `ρ = 0` and `s·μ > 0` he is not preferred | `risk_neutral_never` | CONDITIONAL (on `certEquiv`) |
| **Free pooling is always preferred** (`s = 0`, `n ≥ 2`, `ρ > 0`, `σ² > 0`) | `free_pooling_preferred` | CONDITIONAL (on `certEquiv`) |
| **The take is capped by the risk premium of autarky**: with `ρ ≥ 0` and `σ² ≥ 0`, whatever `n`, a preferred share has `s·μ < (ρ/2)·σ²` | `preferred_share_bound` | CONDITIONAL (on `certEquiv`, `ρ ≥ 0`, `σ² ≥ 0`) |
| Mean 10, variance 20, `ρ = 1/2`, ten households, share 1/10: preferred | `witness` | ILLUSTRATION |
| Reading: a big-man's following lasts while what he keeps is less than the insurance he provides; a chief who raises the take past the risk premium loses the households' reason to pool | none | THESIS |

---

## Label counts

PROVED 31 · PROVED-WEAKER 1 · BRIDGE 0 · CONDITIONAL 5 · NAMED PREMISE 1 · DEFINITION 9 · ILLUSTRATION 3 · THESIS 4 (rows, not declarations).
