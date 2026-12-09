# Codes: roles, hierarchy, dominance and measured flatness in Lean 4

Stylised models in [`lean/Anthro/Codes/`](../lean/Anthro/Codes/) (aggregator `Anthro.Codes`).
They cover how shared codes (roles, titles, kin terms, the rules of an institution) let people
deal with strangers without personal ties, how codes compose with nested hierarchy, how linear
dominance is read from pairwise contests, how prestige deference differs from dominance
deference, and why a group measured as flat on one dimension need not be flat. Each model is
stated with its assumptions. Interpretations of human societies are **THESIS** and are kept
out of theorem statements.

This work answers a limitation of the social time budget in
[`DEMOGRAPHY.md`](DEMOGRAPHY.md) §3 (`Anthro.Demography.TimeBudget`). That model describes a
flat, egalitarian group with no codes, in which every relationship is a personal tie that
costs time. The `codes` branch was cut from `hbe`; the `demography` branch was merged into it
afterwards, so it carries the TimeBudget scope paragraph and the later corrections there.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms (62 theorems checked with `#print axioms`). Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

**The three core results, in one place.**

* Group size is unbounded at a fixed time budget when role categories are unbounded:
  `reach_unbounded` (§1). Without codes it is capped at `⌊T/τ⌋` (`ties_only_bounded`).
* Crossover for adopting a code (ILLUSTRATION): with people per unit of time `1/τ` for ties
  and `n/σ` for a code, the code does better iff `σ/τ < n` (`code_beats_ties_iff`, §1, a
  rearrangement of the inequality).
* Exact reachable size when hierarchy and codes compose: `b^k (b + S)` (`unitSize_eq`, §2),
  with `S = ∑ n_r` (`unitSize_codes`). It is at least the flat size `b` and the codes-only
  size `b + S` (`combined_ge`), and strictly above codes when `b ≥ 2` and `k ≥ 1`
  (`combined_gt_codes`).
* Prestige threshold: deference `d` is traded for access to a model worth copying iff
  `a ≤ d ≤ g` (`prestige_stable_iff`, ILLUSTRATION), and some such `d` exists iff `a ≤ g`
  (`prestige_exists_iff`, §5). The copier gains strictly iff `d < g` (`copier_threshold`,
  ILLUSTRATION).

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**. Results are labelled PROVED where the model is new
here and BRIDGE where they restate a classical result.

---

## 1. Codes substitute for personal ties — `Anthro.Codes.CodeSubstitution`

Model (DEFINITION): a person has social time `T`. A personal tie costs `τ > 0` to keep. A role
code costs `σ > 0` to learn and keep, and lets the person deal appropriately with every member
of a role category of size `n r` without a tie to any of them. With `t` ties and the set `K` of
roles known, the cost is `t τ + |K| σ ≤ T` and the reach is `t + ∑_{r ∈ K} n r`. Categories and
ties are counted as disjoint.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `cost`, `Feasible`, `reach` | Time cost, budget constraint, and number of people dealt with appropriately | DEFINITION | — |
| `feasible_iff` | With `0 < σ` and `t τ ≤ T`, the roles `K` fit alongside `t` ties iff `card K ≤ ⌊(T − t τ)/σ⌋` | PROVED | — |
| `reach_le` | With `0 < σ`, a feasible choice, and every category of size at most `n̄`, reach is at most `t + ⌊(T − t τ)/σ⌋ · n̄` | PROVED | — |
| `ties_only_bounded` | With `0 < τ`, `0 ≤ T` and no codes, reach is at most `⌊T/τ⌋` | PROVED | — |
| `reach_unbounded` | At fixed `T ≥ σ`, with at least one role category, for every `M` some category sizes and a feasible choice reach more than `M` people | PROVED | — |
| `swap_tie_for_code` | If `t + s` ties and the roles `K` are feasible, `r ∉ K` and `σ ≤ s τ`, then `t` ties with `K ∪ {r}` are feasible; new reach plus `s` equals old reach plus `n r` | PROVED | — |
| `code_beats_ties_iff` | With `0 < τ` and `0 < σ`: `1/τ < n/σ ↔ σ/τ < n`. Read with `1/τ` and `n/σ` as people per unit of time through ties and through one code; the statement does not mention `cost` or `reach` (a rearrangement) | ILLUSTRATION | — |

The binding constraint under codes is the number of roles a person can learn, not the number
of people. `⌊T/τ⌋` is the limit of the code-free case only.

THESIS (not proved): human group size is set mainly by shared codes and nested hierarchy, not
by the time needed for personal ties; a limit of the `⌊T/τ⌋` kind describes only the part of
social life carried by personal ties.

## 2. Hierarchy and codes compose — `Anthro.Codes.HierarchyCodes`

Model (DEFINITION): a base unit is a person's `b` personal ties together with the members of
the role categories whose codes are shared in the unit, `S = ∑_r n r` people (disjoint from the
ties): `u 0 = b + S`. Each higher level joins `b` units of the level below through
representatives' ties: `u (l + 1) = b · u l`. The bound for nested layers without codes,
`card_le_pow_of_branching` in `Anthro.SocialStructure.NestedLayers`, is on the
`socialstructure` branch and is not imported here.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `unitSize` | Size of a level-`l` unit with branching `b` and base code reach `S` | DEFINITION | — |
| `unitSize_eq` | `u k = b^k (b + S)` | PROVED | — |
| `unitSize_codes` | With codes for categories of sizes `n r`, the top unit has `b^k (b + ∑ n)` members (an instance of `unitSize_eq`) | ILLUSTRATION | — |
| `combined_ge` | For `b ≥ 1`, `b^k (b + S)` is at least each of `b^(k+1)` (hierarchy only), `b + S` (codes only) and `b` (flat) | PROVED | — |
| `combined_gt_hierarchy` | For `b ≥ 1`, the composed size strictly exceeds hierarchy only iff `S > 0` | PROVED | — |
| `combined_gt_codes` | For `b ≥ 2` and `k ≥ 1`, the composed size exceeds the codes-only size `b + S` | PROVED | — |

## 3. Linear dominance from pairwise contests — `Anthro.Codes.Landau`

Model (DEFINITION): a tournament on `n` people: in every pair exactly one wins. The score `s_i`
is the number of people `i` beats. Landau's index is
`h = 12/(n³ − n) · ∑_i (s_i − (n − 1)/2)²`. With `Q = ∑ s_i (s_i − 1)` and `C = ∑_{i,j,k} cyc i j k`, where
`cyc` is `1` on every ordering of the three members of a cyclic triad (in either direction), so
`C` is six times the number `c` of circular triads, the proof counts each distinct triple by its source (the person who
beats the other two): a triple has one source unless it is cyclic.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Tournament`, `score`, `IsTransitive`, `landau` | Tournament, score, linear order, Landau's index | DEFINITION | Landau 1951, Bull. Math. Biophys. 13, 1–19 [verify] |
| `sum_score` | Scores sum to `n(n − 1)/2` | BRIDGE | — |
| `three_Q_add_cyclic` | `3Q + C = n(n − 1)(n − 2)` with `C = 6c`, i.e. the circular-triad count `c = n(n − 1)(n − 2)/6 − Q/2` | BRIDGE | Kendall & Babington Smith 1940, Biometrika 31, 324–345 [verify] |
| `transitive_iff_no_cyclic` | Transitive iff there is no cyclic triple | PROVED | — |
| `landau_nonneg` | `0 ≤ h` (`n ≥ 2`) | BRIDGE | Landau 1951 [verify] |
| `landau_le_one` | `h ≤ 1` (`n ≥ 2`) | BRIDGE | Landau 1951 [verify] |
| `landau_eq_one_iff` | `h = 1` iff the tournament is transitive (`n ≥ 2`) | BRIDGE | Landau 1951 [verify] |
| `transitive_beats_iff_score` | In a transitive tournament, `i` beats `j` iff `s_j < s_i` | BRIDGE | — |
| `transitive_ext_of_score` | Two transitive tournaments with the same scores are equal | PROVED | — |

On "the score sequence characterises the tournament": this holds for transitive tournaments
(`transitive_ext_of_score`) and not in general. Reversing a cyclic triple keeps every score and
changes the tournament. That counterexample is not formalised here.

## 4. Winner and loser effects make a linear order absorbing — `Anthro.Codes.WinnerLoser`

Model (DEFINITION, ours): each person has a standing `c_i` (confidence, a reputation for
winning). In a round every pair meets once and the higher standing wins. Each win adds `w`,
each loss subtracts `ℓ`, with `w + ℓ ≥ 0`. With `r_i` the number of wins in the round,
`c_i ↦ c_i + w r_i − ℓ (n − 1 − r_i)`. Chase et al. 2002 (PNAS 99, 5744–5749 [verify]) and
Dugatkin 1997 [verify] discuss winner and loser effects; this exact model is stated here.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `rank`, `step`, `traj`, `ofStanding` | Wins in a round, one round's update, standings after `t` rounds, the contest tournament of distinct standings | DEFINITION | — |
| `rank_lt` | Higher standing means at least one more win in the round | PROVED | — |
| `step_gap` | A round widens every gap by at least `w + ℓ` | PROVED | — |
| `traj_gap` | After `t` rounds, `c_j(t) − c_i(t) ≥ c_j − c_i + t(w + ℓ)` whenever `c_i < c_j` | PROVED | — |
| `traj_order_iff` | With distinct initial standings, the order of standings never changes | PROVED | — |
| `traj_injective` | Distinct standings stay distinct | PROVED | — |
| `ofStanding_transitive` | The contest tournament of distinct standings is transitive | PROVED | — |
| `ofStanding_landau` | With `w + ℓ ≥ 0`, distinct initial standings and `n ≥ 2`: after `t` rounds the contest tournament equals the initial one, and Landau's `h = 1` | PROVED | — |

Not modelled here: standings that are tied, or a group whose membership changes. Because the
higher standing always wins, any distinct initial order is absorbing from the first round;
this model says nothing about how an order forms. §4a treats uncertain contests.

### 4a. Uncertain contests with a winner effect — `Anthro.Codes.WinnerLoserRandom`

Model (DEFINITION): a group stands in a given linear order with `m` pairs. Every pair meets
once per round, contests are independent, and when the order has stood for `k` rounds the
higher-ranked party wins each contest with probability `1 − (1 − q) r^k`. Here `q` is the base
win probability of the higher-ranked party (`1/2 < q` in the intended reading) and `r ∈ [0, 1]`
is the winner effect: each round of confirmed order multiplies the chance of an upset by `r`
(`r = 1` is no winner effect). The probability that the order persists for `t` rounds is
defined as `∏_{k<t} (1 − (1 − q) r^k)^m`. This product is the independence assumption written
out, not derived from a probability space.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `persist` | Probability that the order persists for `t` rounds | DEFINITION | — |
| `first_round` | `persist m q r 1 = q^m` (unfolding the product) | ILLUSTRATION | — |
| `persist_no_effect` | With no winner effect, `persist m q 1 t = q^(m t)` (unfolding the product) | ILLUSTRATION | — |
| `persist_tendsto_zero` | With no winner effect, `0 ≤ q < 1` and `m ≥ 1`, the product `persist m q 1 t` tends to `0` as `t → ∞` | PROVED | — |
| `persist_antitone` | With `q, r ∈ [0, 1]`, `persist` never rises with `t` | PROVED | — |
| `persist_ge` | With `0 ≤ r < 1`, `0 ≤ q ≤ 1` and `m(1 − q) ≤ 1 − r`: for every `t`, `persist m q r t ≥ 1 − m(1 − q)/(1 − r)` | PROVED | — |
| `persist_bounded_below` | If moreover `m(1 − q) < 1 − r`, there is `c > 0` with `c ≤ persist m q r t` for every `t` | PROVED | — |

The contrast is the result, stated for the product `persist`: without a winner effect it tends
to `0`; with a strong enough winner effect relative to group size (`m(1 − q) < 1 − r`) it stays
above a fixed positive constant. THESIS (reading, not a theorem about events): read as a
probability under the independence assumption, without a winner effect every order is
eventually overturned, and with one an order, once confirmed, persists forever with probability
bounded away from zero. The bound is sufficient,
not necessary. Not proved: the probability that a particular order forms from equal standings,
since that needs the full chain over all `n!` orders and is not treated here.

## 5. Prestige and dominance deference — `Anthro.Codes.Prestige`

Model (DEFINITION): a copier defers to a skilled model at cost `d ≥ 0` per period. In a
prestige relation the copier gains `g` (access, learning) and the model bears a cost `a` of
being copied. Leaving costs the copier `e ≥ 0`. In a dominance relation the subordinate defers
at cost `d`, gains nothing from it, and stays iff `−d ≥ −e`. Henrich & Gil-White 2001, *The
evolution of prestige: freely conferred deference as a mechanism for enhancing the benefits of
cultural transmission*, Evol. Hum. Behav. 22, 165–196 [verify].

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `PrestigeStable`, `DominanceStable` | Both parties weakly prefer the prestige exchange to ending it; the subordinate weakly prefers staying | DEFINITION | Henrich & Gil-White 2001 [verify] |
| `prestige_stable_iff` | The prestige exchange is stable iff `a ≤ d ≤ g` (a rearrangement of the definition) | ILLUSTRATION | — |
| `copier_threshold` | The copier strictly gains iff `d < g` (a rearrangement) | ILLUSTRATION | — |
| `prestige_exists_iff` | Some deference level sustains the exchange iff `a ≤ g` | PROVED | — |
| `dominance_stable_iff` | Dominance deference persists iff `d ≤ e` (a rearrangement) | ILLUSTRATION | — |
| `exit_separates` | With `0 ≤ e < d`: dominance deference at `d` fails, prestige deference at `d` stays stable whenever `a ≤ d ≤ g`, and the copier's net `g − d` is no worse than leaving | PROVED | — |

THESIS (not proved): Henrich and Gil-White's reading, that prestige deference is freely
conferred in exchange for access to skill, and so survives cheap exit where dominance does not.

## 6. Measured flatness is not flatness — `Anthro.Codes.MeasuredFlatness`

Model (DEFINITION): a person's status is a vector `v : Fin d → ℝ`, ordered coordinatewise. A
measurement is any map `μ` from status vectors to readings. `μ` *ignores* coordinate `c` when
changing `v c` never changes the reading. A coordinate projection that omits `c` is one example.
Contest points that depend only on readings are given by `o a b`, the points to reading `a`
against reading `b`, with one point per contest (`o a b + o b a = 1`).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Ignores`, `lift`, `readingScore`, `cyclic3` | Ignoring a coordinate; statuses varying only in `c`; scores from reading-based contests; the cyclic three-person tournament | DEFINITION | — |
| `restrict_ignores` | Restricting to coordinates that omit `c` ignores `c` | PROVED | — |
| `hidden_chain` | If `μ` ignores `c`, for every `n` there are `n` statuses forming a strict chain (a linear order) with identical readings | PROVED | — |
| `no_information` | If `μ` ignores `c`, every status pattern in `c` (all tied, a strict chain, any depth) is realised by statuses whose readings all equal the same constant | PROVED | — |
| `flat_vs_chain` | A fully tied group and a strict chain of the same size give identical readings | PROVED | — |
| `draw_score_landau_zero` | For `n ≥ 2`, with one point per contest (`o a b + o b a = 1`) and identical readings, every score is `(n − 1)/2` and Landau's `h = 0` | PROVED | — |
| `chain_landau_zero` | For `n ≥ 2`, if `μ` ignores `c` and each contest hands out one point, there is a strict chain of `n` statuses whose reading-based scores give `h = 0` | PROVED | — |
| `cyclic3_landau_zero` | A balanced three-person tournament (each beats the next, cyclically) has `h = 0` | PROVED | — |
| `cyclic3_with_chain` | If `μ` ignores `c`: three statuses in a strict chain with identical readings exist, and the balanced three-person tournament has `h = 0` (the two facts side by side) | ILLUSTRATION | — |

Why the hypothesis is "ignores a coordinate" and not "fewer coordinates": a map into fewer
coordinates that need not be continuous or linear can be injective (`ℝ^d` and `ℝ` have the
same cardinality), so fewer readings alone do not force ties. Leaving some coordinate the
order depends on entirely unread is what does.

`no_information` is the formal sense in which a flat reading carries no information about
hierarchy depth in the unmeasured coordinate: the same reading is compatible with every
pattern there.

THESIS (not proved): some societies described as egalitarian are flat only on the dimension
measured (open aggression, displacement, contest wins) and ordered on others, such as access,
deference, coalition support, information and marriage choice.

**Caveat for the reverse-dominance and time-budget sections.** Reverse dominance (the
coalition results in `Anthro.Power.ReverseDominance`, documented in `docs/POWER.md` §2 on the
`conflictpower` branch) shows how a coalition can suppress an aspiring dominant. That flattens
the measured dimension, contests and open dominance. By the results above it does not show that
the group is flat in the dimensions the measure ignores. The same holds for the flat group in
`Anthro.Demography.TimeBudget`: it is flat by assumption, and a measured flatness elsewhere
would not establish that assumption. `DEMOGRAPHY.md` §3 carries the same caveat.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `CodeSubstitution` | 6 | 3 |
| `HierarchyCodes` | 5 | 1 |
| `Landau` | 21 | 10 |
| `WinnerLoser` | 7 | 4 |
| `WinnerLoserRandom` | 8 | 1 |
| `Prestige` | 5 | 2 |
| `MeasuredFlatness` | 10 | 4 |

Theorem counts include helper lemmas, which carry the label PROVED (helper) in the Lean and
are not tabled. Labels on the rows of this document: PROVED 31, BRIDGE 6, ILLUSTRATION 8,
DEFINITION 7, plus four THESIS paragraphs.
