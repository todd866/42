# Honour, feud and compensation in Lean 4

Lean library: [`lean/Anthro/Honour/`](../lean/Anthro/Honour/), aggregator
[`lean/Anthro/Honour.lean`](../lean/Anthro/Honour.lean). Namespaces
`Unification.Anthro.Honour.{Deterrence, Feud, Compensation, FeudScale}`. Build with
`cd lean && lake build Anthro.Honour`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Persons act: herders and would-be thieves, the kin of a victim and
of an offender, persons who take one side or the other. A lineage is a set of persons sharing an
ancestor, never an agent. Readings about particular regions or peoples are THESIS.

Related modules: `Anthro/PoliticalEconomy/HonourCulture.lean` (the choice between honour and
deference to the rule-tier, with thresholds in enforcement reliability and legitimacy);
`Anthro/Legibility/Segmentary.lean` (lineage segments, imported by `FeudScale`).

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
| **Exact threshold**: for a reputation that alone deters every thief (`qL ≥ Ḡ`), `0 < r < H`, `p ≥ 0`: the reputation pays iff `p < p*` | `honour_pays_iff` | PROVED |
| `L = Ḡ = 1`, `H = 4`, `r = q = 1`: `p* = 3/4`; pays at `p = 1/2`, not at `p = 0.9` | `witness` | ILLUSTRATION |
| Reading: honour norms persist among herders where courts and police are distant, and fade as formal protection becomes reliable | none | THESIS |

## 2. Feud length (`Feud.lean`)

Each killing is answered with probability `ρ`, independently of the past; a compensation option
settles after each killing with probability `w`, independently.

| Claim | Declaration | Status |
|---|---|---|
| The answering probability is constant and independent of history | `lengthProb` | NAMED PREMISE |
| Probability of exactly `n + 1` killings, `ρ^n(1-ρ)`; probability of a finite feud | `lengthProb`, `finiteProb` | DEFINITION |
| The length probabilities sum to `1` for `0 ≤ ρ < 1` | `hasSum_lengthProb` | BRIDGE (geometric distribution) |
| **The feud ends almost surely iff `ρ < 1`** (`0 ≤ ρ ≤ 1`) | `finite_prob_eq_one_iff` | BRIDGE (geometric distribution) |
| **Expected length `1/(1-ρ)`** as `∑ (n+1)·ρ^n(1-ρ)` | `expected_length` | BRIDGE (mean of the geometric distribution) |
| Continuation probability with compensation, `ρ(1-w)`, and its bounds | `contWergild`, `contWergild_bounds` | DEFINITION |
| **Expected length with compensation `1/(1 - ρ(1-w))`** | `wergild_expected_length` | PROVED |
| **Compensation ends even a certain-retaliation feud** (`w > 0`, `ρ ≤ 1`) | `wergild_finite` | PROVED |
| **Compensation shortens the expected feud iff `ρ > 0` and `w > 0`** (`ρ < 1`) | `wergild_shortens_iff` | PROVED |

## 3. Compensation tariffs as a shared code (`Compensation.lean`)

A tariff fixes the payment for each kind of offence in advance. Retaliation is worth `v` to the
victim's kin; a feud lasts `ℓ` killings in expectation, costing the victim's kin `c_V` and the
offender's kin `c_O` per killing. Net retaliation value `R = v - c_V·ℓ`; offender's expected feud
cost `F = c_O·ℓ`.

| Claim | Declaration | Status |
|---|---|---|
| Settlement at `t`: victim's kin accept (`R ≤ t`), offender's kin prefer paying (`t ≤ F`) | `Settles`, `settles_iff` | DEFINITION |
| **The window is nonempty iff `v ≤ (c_V + c_O)·ℓ`**: total expected feud cost covers the value of retaliation | `window_nonempty_iff` | PROVED |
| With `ℓ = 1/(1-ρ)`: nonempty iff `v(1-ρ) ≤ c_V + c_O` | `window_nonempty_iff_rho` | PROVED |
| A feud more likely to be answered can only open the window (`v ≥ 0`) | `window_grows` | PROVED |
| **One tariff for many disputes**: a single payment settles every dispute in a finite set iff every `R i ≤ F j`; the largest `R` then works | `common_tariff_iff` | PROVED |
| Reading: fixed tariffs (wergild, blood money) let kin groups settle without bargaining over each case, and work where feuds are costly to both sides | none | THESIS |

## 4. How many persons a feud draws in (`FeudScale.lean`)

Reuses `Anthro/Legibility/Segmentary.lean`: each person sides with the party whose segment they
share, at the level just below the parties' closest shared ancestor.

| Claim | Declaration | Status |
|---|---|---|
| Persons drawn into a feud: the two sides | `participants` | DEFINITION |
| **Feud size: exactly `2·b^j` persons** when the closest shared ancestor is `j+1` generations up (uniform tree, `b` children per node) | `feud_participants_card` | PROVED |
| **Feud size grows strictly with genealogical distance** (`b ≥ 2`) | `feud_scale_strictMono` | PROVED |
| **With two branches per node, the feud draws in the whole segment of the closest shared ancestor** | `binary_feud_is_whole_segment` | PROVED |
| **With more than two branches, it draws in strictly fewer**: the other branches stand aside | `feud_leaves_bystanders` | PROVED |
| Reading: the more distant the kinship between the parties, the larger the feud, which is why segmentary peoples settle near quarrels quickly and distant ones rarely | none | THESIS |

---

## Label counts

PROVED 15 · BRIDGE 3 · NAMED PREMISE 2 · DEFINITION 7 · ILLUSTRATION 1 · THESIS 3 (rows, not declarations).
