# Demography: marriage payments, fertility choice and social time in Lean 4

Stylised models of human marriage markets, fertility choice and the social time budget, in
[`lean/Anthro/Demography/`](../lean/Anthro/Demography/) (aggregator `Anthro.Demography`).
Each is a stated model with its assumptions listed. Interpretations of human history are
**THESIS** and are kept out of theorem statements.

Not repeated here: the Euler–Lotka equation, the Leslie matrix, Hamilton's force of selection
and the grandmother trade-off are in `Anthro.LifeHistory` (see
[`LIFE_HISTORY.md`](LIFE_HISTORY.md)). Section systems (Kariera, Aranda) are covered by the
separate kinship work and are not touched here.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms. Citations marked [verify] have not been checked against the
source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**.

---

## 1. Bridewealth and dowry — `Anthro.Demography.MarriagePayments`

Model (DEFINITION): in one marriage market (a tier of a stratified society, or a whole
society) men's side offers `D` marriage positions (`D = w N_m` when each man may take `w`
wives) and `S` women seek marriage. A marriage is worth `V_m` to the groom's side and `V_f` to
the bride's side; staying unmarried is worth `u_m`, `u_f`; the marital surpluses
`S_m = V_m − u_m` and `S_f = V_f − u_f` are positive. A payment `t` passes from the groom's
side to the bride's: `t > 0` is bridewealth, `t < 0` dowry. `Stable t`: both sides accept;
with positions unfilled no groom's side can profitably outbid; with women unmatched no
bride's side can profitably underbid.

NAMED PREMISE (market premise): marriage payments are set by a stable assignment in a market
of interchangeable partners on each side, with transfers. Every theorem below is proved about
`Stable`; reading it as a statement about real payments is CONDITIONAL on this premise.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Market`, `Market.Sm`, `Market.Sf`, `Stable` | Market data, surpluses, stability of a payment | DEFINITION | Becker 1991, *A Treatise on the Family*, ch. 3–4 [verify] |
| `stable_of_scarce_women` | `S < D`, `0 < S_m`, `0 < S_f`: the stable payment is exactly `S_m` (bridewealth; the bride's side takes the groom's side's whole surplus) | CONDITIONAL | Becker 1991 [verify] |
| `stable_of_scarce_positions` | `D < S`, `0 < S_m`, `0 < S_f`: the stable payment is exactly `−S_f` (dowry) | CONDITIONAL | Gaulin & Boster 1990, *Dowry as female competition*, Am. Anthropol. 92, 994–1005 [verify] |
| `stable_of_balanced` | `D = S`: the stable payments are exactly `[−S_f, S_m]` | CONDITIONAL | — |
| `balanced_sign_free` | `D = S`, `0 < S_m`, `0 < S_f`: some stable payment is positive and some is negative, so the market does not fix the sign | CONDITIONAL | — |
| `bridewealth_iff` | Some payment is stable and every stable payment is bridewealth iff `S < D` | CONDITIONAL | Gaulin & Boster 1990 [verify] |
| `dowry_iff` | Some payment is stable and every stable payment is dowry iff `D < S` | CONDITIONAL | Gaulin & Boster 1990 [verify] |
| `polygyny_bridewealth` | `D = w N_m` (each man may take `w` wives) and `S < D`, with `0 < S_m` and `0 < S_f`: every stable payment is positive | CONDITIONAL | Gaulin & Boster 1990 [verify] |

"Scarce in effective value" is captured by counting within the relevant market: positions
`D` (which polygyny multiplies) against women `S`. Not modelled: differences in quality within
a side, payments to kin rather than the couple, and indirect dowry.

THESIS (not proved): Gaulin and Boster's reading. Bridewealth is common where polygyny is
allowed, because polygyny multiplies the positions on offer. Dowry is concentrated in
monogamous, stratified societies, where women of a tier compete for the few grooms at or
above it. Which side of the inequality a society falls on is an empirical question.

---

## 2. The quantity–quality trade-off — `Anthro.Demography.QuantityQuality`

Model (DEFINITION): income `I > 0`; number of children `n > 0`, quality per child `q > 0`; each
child costs `p > 0` plus `c > 0` per unit of quality, so `n (p + q c) = I`. Preferences
`α log n + β log q` with `0 < β < α`; `β/α` is the preference weight on quality. With the
budget substituted, `U q = α log (I/(p + q c)) + β log q`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `U`, `qstar`, `nstar` | Utility in `q`; `q* = β p/((α − β) c)`; `n* = I (α − β)/(α p)` | DEFINITION | Becker & Lewis 1973, J. Polit. Econ. 81, S279–S288 [verify] |
| `qq_optimum` | `q* > 0` maximises `U` over all `q > 0` (proof by Jensen's inequality for `log`) | PROVED | — |
| `qq_budget` | `n* (p + q* c) = I` | PROVED | — |
| `nstar_deriv` | Exactly, `n*(β₂) − n*(β₁) = −(I/(α p)) (β₂ − β₁)` | PROVED | — |
| `nstar_strictAnti` | The optimal number of children strictly falls as the weight on quality rises | PROVED | — |
| `qstar_strictMono` | Optimal quality strictly rises with the weight on quality | PROVED | — |

Uniqueness of the maximiser is not proved. With log preferences `n*` does not depend on the
price of quality `c`; that is an artefact of the functional form. The quantity effect here
comes through preferences (the weight `β`), not through Becker and Lewis's shadow-price
interaction, which the budget `p + q c` contains but the comparative static does not isolate.

THESIS (not proved): the demographic transition. When the returns to schooling and skill
rise, parents shift from more children to fewer, more costly ones, and fertility can fall
while income rises.

---

## 3. Social time and personal ties — `Anthro.Demography.TimeBudget`

Model (DEFINITION): social time `T ≥ 0` per period; each tie needs a servicing session of
length `τ > 0` per period. One-to-one servicing (a visit, grooming) covers one tie per
session; a broadcast channel (conversation) covers up to `k ≥ 1` ties per session, so `N`
ties need `⌈N/k⌉` sessions.

**Scope.** This is a model of a flat, egalitarian, code-free group in which every member is
reached through a uniform pairwise tie. It bounds the number of personal ties a person can
service, not the size of a human group. `⌊T/τ⌋` is the limit of this one structure, not a
general human limit:

* **Hierarchy.** Human groups are usually layered. Nested layers are formalised on the
  `socialstructure` branch (`Anthro/SocialStructure/NestedLayers.lean`): with at most `b` units
  per unit at each of `k` levels, the population is at most `b^k`
  (`card_le_pow_of_branching`). Its companion `layered_time_uniform` shows that nesting alone,
  with a uniform cost per relationship, does not relax a time budget; what relaxes it is that
  higher levels are not serviced tie by tie.
* **Flatness is maintained, not default.** Egalitarian groups keep their flatness by
  collective action against aspiring dominants (reverse dominance; Boehm 1993). That is
  formalised on the `conflictpower` branch (`Anthro/Power/ReverseDominance.lean`,
  `exists_suppressing_iff`, `additive_winning_iff`, `kmin_pivotal`).
* **Codes.** Shared codes (roles, titles, kin terms, the rules of a game) let a person deal
  appropriately with strangers without a pairwise tie. A model of that substitution is in
  `Anthro.Codes` (on the `codes` branch).

**Measured flatness is not flatness.** A group that reads as flat on one dominance measure
(pairwise aggression or displacement wins, Landau's `h`) can still be strictly ordered in
dimensions the measure ignores: access, deference, coalition support, information, marriage
choice. `Anthro.Codes.MeasuredFlatness` (on the `codes` branch) proves that a measurement
dropping any coordinate the order depends on is compatible with a total order whose measured
image is completely tied, and with any hierarchy depth in the unmeasured coordinates. The
same caveat applies to the reverse-dominance pointer above: suppressing an aspiring dominant
flattens the measured dimension, which is not shown to flatten the others.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `GroomFeasible`, `sessions`, `BroadcastFeasible`, `capacity` | `N τ ≤ T`; `⌈N/k⌉`; `⌈N/k⌉ τ ≤ T`; `T/τ` | DEFINITION | Dunbar 1993, Behav. Brain Sci. 16, 681–735 [verify] |
| `groom_feasible_iff` | `N` ties feasible one-to-one iff `N ≤ ⌊T/τ⌋` | PROVED | — |
| `groom_capacity` | The one-to-one maximum is exactly `⌊T/τ⌋` | PROVED | — |
| `capacity_linear` | Real capacity `T/τ` is linear in social time (definitional) | ILLUSTRATION | — |
| `broadcast_feasible_iff` | With broadcast to `k`, `N` ties feasible iff `N ≤ k ⌊T/τ⌋` | PROVED | — |
| `broadcast_capacity` | The broadcast maximum is exactly `k` times the one-to-one maximum | PROVED | — |
| `broadcast_one` | `k = 1` is one-to-one servicing (definitional) | ILLUSTRATION | — |

Not modelled: hierarchy, shared codes, ties needing different servicing times, cognitive
limits on the number of ties tracked, and listeners who are not all ties of the speaker.

THESIS (not proved): language as cheap grooming (Dunbar 1996, *Grooming, Gossip, and the
Evolution of Language* [verify]). Conversation reaches several listeners at once, so the same
social time can sustain more personal ties. The theorem gives the exact `k`-fold scaling of
the personal-tie count under a fixed time per tie, within the flat, code-free scope above. It
does not fix `k`, and it does not show that human group size was ever limited this way.

---

## Declaration count

| Module | Theorems/lemmas | Definitions |
|---|---:|---:|
| `MarriagePayments` | 7 | 4 |
| `QuantityQuality` | 6 | 3 |
| `TimeBudget` | 7 | 4 |

Labels on the rows of this document: CONDITIONAL 7, PROVED 9, ILLUSTRATION 2, DEFINITION 3, plus one NAMED
PREMISE and three THESIS statements in prose. No row is labelled BRIDGE: these are stylised
models, not textbook theorems re-proved. Helper lemmas not listed: `log_jensen`,
`sessions_le_iff`.
