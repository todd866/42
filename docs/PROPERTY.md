# Property in Lean 4: inheritance, ownership conventions, tenure and marriage rights

Lean library: [`lean/Anthro/Property/`](../lean/Anthro/Property/), aggregator
[`lean/Anthro/Property.lean`](../lean/Anthro/Property.lean). Namespaces
`Unification.Anthro.Property.{Inheritance, Bourgeois, Tenure, MarriageRights}`. Build with
`cd lean && lake build Anthro.Property`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Persons act: estate holders and their heirs, owners and intruders,
cultivators and those who might expropriate them, users of a resource, a groom's kin and a
bride's kin. Property here is a set of claims that other persons recognise, not a thing a
collective holds.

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

## 1. Inheritance rules and the persistence of large estates (`Inheritance.lean`)

Stylised model. A founder holds an estate `W₀ > 0`; each generation it is multiplied by
`g > 0` and its holder passes it to `k ≥ 1` heirs, either equally (partible inheritance) or all to
one (primogeniture).

| Claim | Declaration | Status |
|---|---|---|
| Estate counts and sizes under the two rules, by generation | `partibleCount`, `partibleSize`, `primoSize`, `primoCount` | DEFINITION |
| **Partible inheritance**: after `t` generations, `k^t` estates of `W₀·(g/k)^t` each | `partible_count`, `partible_size` | PROVED |
| **Primogeniture**: one estate of `W₀·g^t` | `primo_size` | PROVED |
| One estate under primogeniture (constant by definition) | `primo_count` | DEFINITION |
| Total wealth is `W₀·g^t` under both rules; they differ only in division | `total_equal` | PROVED |
| **Primogeniture: the estate grows every generation iff `g > 1`** | `primo_strictMono_iff` | PROVED |
| **Partible: the estate shrinks every generation iff `k > g`** | `partible_shrinks_iff` | PROVED |
| ... and then tends to zero | `partible_tendsto_zero` | PROVED |
| **How long a partible elite lasts**: with `k > g`, `0 < E ≤ W₀`, a generation-`t` estate is at least `E` iff `t ≤ log(W₀/E)/log(k/g)`; elite status ends at the same generation for every line | `partible_elite_iff` | PROVED |
| **Primogeniture keeps one elite estate every generation** (`g ≥ 1`) | `primo_elite_forever` | PROVED |
| The primogeniture count divided by the partible count is `1/k^t` | `primo_elite_share` | DEFINITION (unfolding of the counts) |
| The partible count minus the primogeniture count is `k^t - 1` (`k ≥ 1`) | `primo_landless` | PROVED |
| Readings: the partible count `k^t` is the number of a founder's generation-`t` descendants, so under primogeniture `1` of them holds the estate and `k^t - 1` hold none (the model has no type of descendants); primogeniture reproduces a landed elite while making most of its descendants propertyless (younger sons go to the church, the army, trade or emigration); partible inheritance dissolves estates within a computable number of generations unless growth keeps pace with the number of heirs | none | THESIS |

## 2. Property as a convention: the bourgeois strategy (`Bourgeois.lean`)

J. Maynard Smith (1982), *Evolution and the Theory of Games*, Cambridge University Press,
doi 10.1017/CBO9780511806292 [verify chapters]. Two persons dispute a resource of value `V > 0`; Hawk
escalates, Dove displays and yields; an escalated loss costs `C`. In each dispute one party is
the owner and the other the intruder, each role equally likely; the role changes no payoff.
Strategies are mixed: a probability of Hawk as owner and as intruder.

| Claim | Declaration | Status |
|---|---|---|
| Hawk–Dove payoff, role-conditioned strategies, payoff averaged over roles, valid strategies | `hd`, `Strat`, `payoff`, `Valid` | DEFINITION |
| Strict Nash and evolutionarily stable strategy (Maynard Smith's two conditions) | `StrictNash`, `ESS` | DEFINITION |
| Bourgeois `(Hawk as owner, Dove as intruder)` and anti-bourgeois `(Dove as owner, Hawk as intruder)` | `bourgeois`, `antibourgeois`, `valid_bourgeois`, `valid_antibourgeois` | DEFINITION |
| A strict Nash strategy is an ESS | `strict_imp_ess` | BRIDGE (Maynard Smith 1982) |
| **Bourgeois is strict Nash iff `V < C`** (`V > 0`), against every mixed deviation | `bourgeois_strict_iff` | BRIDGE (Maynard Smith 1982) |
| **Bourgeois is an ESS** for `0 < V < C` | `bourgeois_ess` | BRIDGE (Maynard Smith 1982) |
| **Anti-bourgeois is strict Nash iff `V < C`** (`V > 0`), against every mixed deviation; an ESS for `0 < V < C` | `antibourgeois_strict_iff`, `antibourgeois_ess` | BRIDGE (Maynard Smith 1982) |
| Both conventions give each person `V/2` | `conventions_payoff_equal` | PROVED |
| Without the role cue, for `0 < V < C`, neither pure Hawk nor pure Dove is a Nash equilibrium | `symmetric_no_pure_ess` | BRIDGE (Maynard Smith 1982) |
| Reading: the payoffs do not choose between the two conventions; which one holds is set by a cue that carries no payoff (who held the thing first). Property is in this sense a code that persons share, not a fact about the resource | none | THESIS |

## 3. Land tenure, investment, and when rights emerge (`Tenure.lean`)

H. Demsetz (1967), "Toward a theory of property rights", *American Economic Review*
57(2):347–359 [verify DOI]. Stylised models, not Demsetz's. The emergence model reuses the
linear commons of `Anthro/Commons/Tragedy.lean` (imported).

| Claim | Declaration | Status |
|---|---|---|
| The cultivator is risk-neutral: an investment is judged by its expected return | `Invests`, `invPayoff` | NAMED PREMISE |
| Investment `I` returning `R`, lost with expropriation probability `p`, pays iff `I < (1-p)R` | `Invests` | DEFINITION |
| **Exact threshold**: it pays iff `p < 1 - I/R` (`R > 0`) | `invests_iff` | PROVED |
| **Titling preserves investment** (`R ≥ 0`): lowering `p` never turns it off | `titling_preserves` | PROVED |
| Continuous investment `x ≥ 0` with return `a·√x`, kept with probability `1-p`; candidate optimum `((1-p)a/2)²` | `invPayoff`, `optInv` | DEFINITION |
| **Optimal investment** (`p ≤ 1`, `a ≥ 0`): `((1-p)a/2)²` is the unique maximiser over `x ≥ 0` | `optimal_investment` | PROVED |
| **Titling raises investment**: the optimum strictly rises as `p` falls (`a > 0`, `p ≤ 1`) | `investment_strictAnti` | PROVED |
| Internalisation gain with `n ≥ 1` users: optimal rent minus open-access Nash rent; rights pay iff the enforcement cost `F` is below it | `gain`, `RightsPay` | DEFINITION |
| The users share the gain and the enforcement cost, so comparing totals is comparing each user's share (persons decide; the totals summarise their shares) | `RightsPay` | NAMED PREMISE |
| **The gain, exactly** (`n ≥ 1` is the case of interest): `(K²/(4b))·((n-1)/(n+1))²` | `internalisation_gain_eq` | PROVED |
| With one user there is nothing to internalise | `sole_user_no_gain` | PROVED |
| **The gain rises with the number of users** (`n ≥ 1`) | `gain_mono` | PROVED |
| Demsetz condition in closed form: rights pay iff `F < (K²/(4b))·((n-1)/(n+1))²` | `rights_emerge_iff` | DEFINITION (unfolding with the gain formula) |
| **Rights pay for every large enough number of users iff `F < K²/(4b)`** (the whole optimal rent) | `rights_eventually_iff` | PROVED |
| Reading: a higher price for the product raises `K` and so the bound | none | THESIS |
| Readings: titling raises investment where expropriation risk binds; rights in a resource appear when rising value or rising numbers of users push the internalisation gain above the cost of enforcing exclusion (Demsetz's fur-trade example) | none | THESIS |

## 4. Marriage payments as payment for transferred rights (`MarriageRights.lean`)

See J. Goody and S. J. Tambiah (1973), *Bridewealth and Dowry*, Cambridge University Press. In
the model used here, a marriage transfers a set `T` of rights from the bride's kin to the groom's kin; right `i` is
worth `a i` to the groom's side and costs the bride's kin `c i`; apart from the rights the bride's
kin value the marriage at `w`. This complements a market model of marriage payments in which the stable payment is set by the
scarcity of brides or of marriage positions: here the transferred rights set the range of
payments both sides accept. The complement is prose only: `MarriageRights.lean` imports no
market model and proves nothing about one.

| Claim | Declaration | Status |
|---|---|---|
| Groom's side accepts, bride's kin accept, the lowest payment the kin accept | `GroomAccepts`, `KinAccept`, `floor` | DEFINITION |
| The acceptable payments: `∑_T c - w ≤ t ≤ ∑_T a` | `acceptable_iff` | DEFINITION (rearranged) |
| **Some payment works iff** `∑_T c - w ≤ ∑_T a` | `exists_acceptable_iff` | PROVED |
| **One more right raises the floor by exactly its cost to the bride's kin** | `floor_insert` | PROVED |
| ... and the ceiling by exactly its value to the groom's side | `ceiling_insert` | DEFINITION (sum over one more element) |
| More rights transferred, higher floor (`c ≥ 0`) | `floor_mono` | PROVED |
| **Bride service**: labour worth `ℓ > 0` per season for `d` seasons is accepted by the bride's kin iff `d ≥ floor/ℓ` | `bride_service_iff` | PROVED |
| Transferring more rights lengthens the minimum service | `bride_service_mono` | PROVED |
| Two rights each costing 2 and worth 3, `w = 1`: floor 1 for one right, 3 for both; payments 3 and 6 accepted by both sides, 2.9 refused by the bride's kin | `witness` | ILLUSTRATION |
| Readings: bridewealth is higher where children join the father's lineage (more rights move); bride service stands in for bridewealth where there is little movable wealth | none | THESIS |

---

## Label counts

PROVED 23 · BRIDGE 5 · NAMED PREMISE 2 · DEFINITION 13 · ILLUSTRATION 1 · THESIS 5 (rows, not declarations).
