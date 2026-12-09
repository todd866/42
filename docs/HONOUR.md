# Honour, feud and compensation in Lean 4

Lean library: [`lean/Anthro/Honour/`](../lean/Anthro/Honour/), aggregator
[`lean/Anthro/Honour.lean`](../lean/Anthro/Honour.lean). Namespaces
`Unification.Anthro.Honour.{Deterrence, Feud, Compensation, FeudScale, HostMeal}`. Build with
`cd lean && lake build Anthro.Honour`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Persons act: herders and would-be thieves, the kin of a victim and
of an offender, persons who take one side or the other. A lineage is a set of persons sharing an
ancestor, never an agent. Readings about particular regions or peoples are THESIS.

Related modules: `Anthro/PoliticalEconomy/HonourCulture.lean` (the choice between honour and
deference to the rule-tier, with thresholds in enforcement reliability and legitimacy);
`Anthro/Legibility/Segmentary.lean` (lineage segments, imported by `FeudScale`);
`Anthro/PoliticalEconomy/PoliticalReligion.lean` (exit penalties and lock-in, e.g.
`irreversible_complicity_strongest_lockin`), the nearest existing treatment of lock-in;
`Anthro/Ritual/CostlyRitual.lean` (separation, imported by `HostMeal`).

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

## 1. A reputation for retaliation as protection (`Deterrence.lean`)

R. E. Nisbett and D. Cohen (1996), *Culture of Honor: The Psychology of Violence in the South*,
Westview Press (reissued by Routledge, doi 10.4324/9780429501142). Stylised: a would-be thief
weighs gain `G` against loss `L > 0` if caught; officials catch him with probability `p`, and he
believes the herder retaliates with probability `q`. Thieves' gains are spread uniformly on
`[0, Ḡ]`; a herder's reputation costs `r` and saves theft losses `H` on the thieves it deters
beyond formal protection.

| Claim | Declaration | Status |
|---|---|---|
| A thief is deterred iff `G ≤ (p + q)·L` | `Deterred`, `deterred_iff` | DEFINITION |
| Thieves' gains uniform on `[0, Ḡ]`; the thief is risk-neutral and probabilities add | `repValue` | NAMED PREMISE |
| Value of the reputation, `H·(min 1 ((p+q)L/Ḡ) - min 1 (pL/Ḡ)) - r` | `repValue` | DEFINITION |
| `min 1 (x + b) - min 1 x` is antitone in `x` (`b ≥ 0`) | `min_gap_antitone` | PROVED |
| **The value of the reputation falls (weakly) as formal protection `p` rises** | `repValue_antitone` | PROVED |
| **Once `p·L ≥ Ḡ`, the reputation is pure cost** (`-r`) | `repValue_of_strong_formal` | PROVED |
| Threshold `p* = (Ḡ/L)(1 - r/H)` | `pStar` | DEFINITION |
| **Exact condition** (`p, q ≥ 0`, `H, r > 0`): the reputation pays iff `r < H·qL/Ḡ` (it deters enough extra thieves) and `p < p*` | `honour_pays_iff` | PROVED |
| For a reputation that alone deters every thief (`qL ≥ Ḡ`) and `r < H`: pays iff `p < p*` | `honour_pays_iff_strong` | PROVED |
| `L = Ḡ = 1`, `H = 4`, `r = q = 1`: `p* = 3/4`; pays at `p = 1/2`, not at `p = 0.9` | `witness` | ILLUSTRATION |
| Reading: honour norms persist among herders where courts and police are distant, and fade as formal protection becomes reliable | none | THESIS |

## 2. Feud length (`Feud.lean`)

Each killing is answered with probability `ρ`, independently of the past; a compensation option
settles after each killing with probability `w`, independently.

| Claim | Declaration | Status |
|---|---|---|
| The answering probability is constant and independent of history; with compensation, settlement is tried after each killing, before retaliation, independently with probability `w` | `lengthProb`, `contWergild` | NAMED PREMISE |
| Probability of exactly `n + 1` killings, `ρ^n(1-ρ)`; probability of a finite feud | `lengthProb`, `finiteProb` | DEFINITION |
| The length probabilities sum to `1` for `0 ≤ ρ < 1` | `hasSum_lengthProb` | BRIDGE (geometric distribution; e.g. W. Feller (1968), *An Introduction to Probability Theory and Its Applications*, vol. 1 [verify source]) |
| **The feud ends almost surely iff `ρ < 1`** (`0 ≤ ρ ≤ 1`) | `finite_prob_eq_one_iff` | BRIDGE (geometric distribution [verify source]) |
| **Expected length `1/(1-ρ)`** as `∑ (n+1)·ρ^n(1-ρ)` | `expected_length` | BRIDGE (mean of the geometric distribution [verify source]) |
| Continuation probability with compensation, `ρ(1-w)`, and its bounds | `contWergild`, `contWergild_bounds` | DEFINITION |
| Expected length with compensation `1/(1 - ρ(1-w))` (when `ρ(1-w) < 1`): `expected_length` at continuation `ρ(1-w)` | `wergild_expected_length` | BRIDGE (corollary of `expected_length`) |
| **Compensation ends even a certain-retaliation feud** (`w > 0`, `ρ ≤ 1`) | `wergild_finite` | PROVED |
| **Compensation shortens the expected feud iff `ρ > 0` and `w > 0`** (`ρ < 1`) | `wergild_shortens_iff` | PROVED |

## 3. Compensation tariffs as a shared code (`Compensation.lean`)

A tariff fixes the payment for each kind of offence in advance. Retaliation is worth `v` to the
victim's kin; a feud lasts `ℓ` killings in expectation, costing the victim's kin `c_V` and the
offender's kin `c_O` per killing (`ℓ = 1/(1-ρ)` is the value of `expected_length`; the link is in
prose, `Compensation` does not import `Feud`). Net retaliation value `R = v - c_V·ℓ`; offender's
expected feud cost `F = c_O·ℓ`.

| Claim | Declaration | Status |
|---|---|---|
| Payoffs: the victim's kin get `t` by accepting, `R` by retaliating; the offender's kin get `-t` by paying, `-F` by refusing; settlement at `t` is an equilibrium if neither side gains by deviating | `victimPayoff`, `offenderPayoff`, `Settles` | DEFINITION |
| Settlement is an equilibrium iff `R ≤ t ≤ F` | `settles_iff` | DEFINITION (unfolding of the payoffs) |
| **The window is nonempty iff `v ≤ (c_V + c_O)·ℓ`**: total expected feud cost covers the value of retaliation | `window_nonempty_iff` | PROVED |
| With `ℓ = 1/(1-ρ)` and `ρ < 1` (on the probability reading also `0 ≤ ρ`): nonempty iff `v(1-ρ) ≤ c_V + c_O` | `window_nonempty_iff_rho` | PROVED |
| A feud more likely to be answered can only open the window (`v ≥ 0`) | `window_grows` | PROVED |
| **One tariff for many disputes**: a single payment settles every dispute in a finite set iff every `R i ≤ F j` | `common_tariff_iff` | PROVED |
| ... and then the largest `R` is such a tariff | `max_tariff_settles` | PROVED |
| Reading: fixed tariffs (wergild, blood money) let the kin of victims and offenders settle without bargaining over each case, and work where feuds are costly to both sides | none | THESIS |

## 4. How many persons a feud draws in (`FeudScale.lean`)

Reuses `Anthro/Legibility/Segmentary.lean`: each person sides with the party whose segment they
share, at the level just below the parties' closest shared ancestor.

| Claim | Declaration | Status |
|---|---|---|
| Persons drawn into a feud: the two sides | `participants` | DEFINITION |
| **Feud size: exactly `2·b^j` persons** when the closest shared ancestor is `j+1` generations up (uniform tree, `b` children per node) | `feud_participants_card` | PROVED |
| **Feud size grows strictly with genealogical distance**: of two feuds of one person, the one with the more distant opponent draws in strictly more persons (`b ≥ 2`) | `feud_scale_strictMono` | PROVED |
| **The persons drawn in are the segment of the closest shared ancestor.** As first posed this holds for every tree; it holds exactly only with two branches per node. In general the feud draws in the two child segments containing the parties, `2·b^j` of the `b^(j+1)` persons in the shared segment | `binary_feud_is_whole_segment` | PROVED-WEAKER |
| **With more than two branches, it draws in strictly fewer**: the other branches stand aside | `feud_leaves_bystanders` | PROVED |
| Reading: the more distant the kinship between the parties, the more persons a feud draws in, so persons in segmentary lineages settle near quarrels quickly and distant ones rarely | none | THESIS |

## 5. The host-pays meal as a status code (`HostMeal.lean`)

Generic and stylised; no real persons or events. A host pays; each guest orders a price level
`x ∈ [0, X]`. A considerate guest values spending the host's money at `v_C` per unit, an
exploitative one at `v_E` (both positive); a guest the host infers to be considerate gets later
favour worth `V ≥ 0`. A guest keeping the reputation orders the threshold `x̄`; one giving it up
orders `X`.

| Claim | Declaration | Status |
|---|---|---|
| Separation at `x̄`: `v_C X ≤ v_C x̄ + V` and `v_E x̄ + V ≤ v_E X` | `SeparatesAt` | DEFINITION |
| The host treats a guest as considerate iff the order is at most `x̄`; guests value spending and later favour linearly | `payoff` | NAMED PREMISE |
| Guest payoff `v·x + (V if x ≤ x̄)`; equilibrium: `x̄` is the considerate guest's best order on `[0, X]` and `X` the exploitative guest's | `payoff`, `Equilibrium` | DEFINITION |
| **The separation inequalities are exactly the equilibrium conditions** (`0 ≤ x̄ < X`) | `equilibrium_iff` | PROVED |
| Separation in the costly-signal form `v_C(X - x̄) ≤ V ≤ v_E(X - x̄)`, via `CostlyRitual.separation_iff` | `separates_iff` | DEFINITION (rearranged, through `separation_iff` in `Anthro/Ritual/CostlyRitual.lean`) |
| **The separating thresholds**: `X - V/v_C ≤ x̄ ≤ X - V/v_E` | `separates_iff_threshold` | PROVED |
| Most generous separating threshold `x̄* = X - V/v_E` | `xbarStar` | DEFINITION |
| **Existence**: some `x̄ ∈ [0, X)` separates (the two types order differently) iff `0 < V ≤ v_E X` and `v_C ≤ v_E` (single crossing) | `separating_exists_iff` | PROVED |
| The separating thresholds form an interval; `x̄*` is its upper end (`v_C ≤ v_E`) | `xbarStar_separates` | PROVED |
| **"Order the cheapest" is the limit case**: `x̄* = 0` iff `V = v_E X` | `cheapest_norm_iff` | PROVED |
| Pooling at the cheapest item: ordering `0` is a best order for both types | `PoolsAtCheapest` | DEFINITION |
| **When the norm arises**: both types pool at the cheapest item iff `V ≥ v_E X` (`0 < v_C ≤ v_E`, `X, V ≥ 0`); this meets the separating range at `V = v_E X` | `pooling_at_cheapest_iff` | PROVED |
| Rank convention: guests are indexed by `k : ℕ`, a larger `k` lying further below the payer; the payer is not an index. Deference: a guest further below the payer depends more on her favour, so `V` is monotone in `k` | `order_antitone_rank` | NAMED PREMISE |
| **Lower rank, lower order**: `x̄*` is antitone in rank | `order_antitone_rank` | CONDITIONAL (on deference) |
| `x̄*` stays on the menu: `0 ≤ x̄* ≤ X` when `v_E > 0` and `0 ≤ V ≤ v_E X` (pooling at the cheapest item is `pooling_at_cheapest_iff`, for `V ≥ v_E X`) | `xbarStar_on_menu` | PROVED |
| **The menu makes rank legible**: with `V` strictly monotone (`v_E > 0`), distinct ranks have distinct thresholds `x̄*(V k)` | `rank_legible` | CONDITIONAL (on deference) |
| Reading: considerate guests' orders reveal rank. This needs, beyond `rank_legible`, `V k ∈ [0, v_E X)` and considerate guests ordering `x̄*`; compare `Anthro/Legibility/TaxCode.lean`, link in prose | none | THESIS |
| **No stake, no restraint**: with `V = 0` the only separating threshold in `[0, X]` is `X` | `no_stake_no_restraint` | PROVED |
| **With no stake, ordering `X` is optimal whatever the type and whatever threshold the host uses** | `no_stake_best_order` | PROVED |
| Scoring is linear: audience A adds `a` per unit complained about, audience B subtracts `b·ν` per unit | `scoreA`, `scoreB` | NAMED PREMISE |
| Scores of a public complaint about `m` spent by a guest of need `ν`: `+a m` under the restraint code, `-b ν m` under the need code | `scoreA`, `scoreB` | DEFINITION |
| The score changes are positive under A and negative under B (`a, b, ν, m > 0`) | `complaint_scores` | DEFINITION (signs of the scores) |
| **Net effect negative iff `w_B b ν > w_A a`** (`m > 0`); for `w_A > 0` and `b·ν > 0`, equivalently `w_B/w_A > a/(bν)` | `complaint_net_negative_iff`, `complaint_net_negative_iff_ratio` | PROVED |
| Reading: one act can be scored by colliding codes, so the same complaint raises a person's standing with one audience and lowers it with another | none | THESIS |

---

## Label counts

PROVED 25 · PROVED-WEAKER 1 · BRIDGE 4 · CONDITIONAL 2 · NAMED PREMISE 5 · DEFINITION 15 · ILLUSTRATION 1 · THESIS 5 (rows, not declarations).
