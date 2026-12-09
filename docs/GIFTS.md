# Gifts: reciprocity, competitive giving and circulating valuables

Lean: `lean/Anthro/Gifts/` (aggregator `Anthro.Gifts`). Stylised models of giving as a status
code. Persons give, owe and compete; no group acts as a unitary agent. Only the incentive structure
is modelled; readings about real societies are THESIS.

Sources:

- M. Mauss (1925), "Essai sur le don: forme et raison de l'échange dans les sociétés archaïques",
  *L'Année sociologique*, n.s. 1:30–186 [verify pages].
- M. R. Baye, D. Kovenock and C. G. de Vries (1996), "The all-pay auction with complete
  information", *Economic Theory* 8(2):291–305, doi 10.1007/BF01211819.
- Y.-K. Che and I. Gale (1998), "Caps on political lobbying", *American Economic Review*
  88(3):643–651 [verify].
- B. Malinowski (1922), *Argonauts of the Western Pacific*, London: Routledge.
- M. D. Sahlins (1972), *Stone Age Economics*, Chicago: Aldine–Atherton, ch. 5.

## 1. Gift and counter-gift (`GiftExchange.lean`)

Two persons alternate gifts. A gift costs the giver `c` and is worth `g` to the receiver; the
counter-gift is due next period (the window), and failing it ends the relationship. Discount
`δ ∈ [0, 1)`.

| Declaration | Statement | Label |
|---|---|---|
| `debtor_stream_hasSum` | Honouring every obligation, from just after receiving, is worth `(δg − c)/(1 − δ²)` | PROVED |
| `honourValue` | That value | DEFINITION |
| `reciprocity_sustained_iff` | Honouring is weakly better than walking away (`0`) iff `c ≤ δ·g` | PROVED |
| `reciprocity_strict_iff` | Strictly better iff `c < δ·g` | PROVED |
| `giftBalance`, `marketBalance` | Running balance under alternating gifts (`±g`) and under immediate equivalent return (`0`) | DEFINITION |
| `gift_balance_ne_zero` | After every gift (`n ≥ 1`, `g ≠ 0`) the balance is nonzero: someone owes someone | PROVED |
| `market_balance_zero` | Market balance is `0` after every exchange (by definition) | DEFINITION |
| `creditorStake` | Stake of a creditor in a particular partner: `δ·B` | DEFINITION |
| `stake_ne_zero_iff` | For `δ > 0`, the stake is nonzero iff the account is open | PROVED |
| `gift_stake_open` | Under gift exchange, after every gift someone has a nonzero stake in the partner | PROVED |
| `market_no_stake` | Under market exchange, no one ever has a stake in the particular partner | PROVED |
| `gift_stake` | The creditor's stake is `δg > 0`; the debtor's is positive iff `c < δg` | PROVED |
| (reading) | "A gift is a debt that keeps the relationship alive": exactly, an open balance exists after every gift and never after market exchange, and only an open balance gives a stake in meeting the same partner again | THESIS |

## 2. Potlatch as competitive giving (`Potlatch.lean`)

Two rivals give away wealth for a status prize `V > 0`; the larger gift wins and both gifts are
spent: an all-pay auction.

| Declaration | Statement | Label |
|---|---|---|
| `payoff` | Payoff of bid `b` against opponent distribution `F`: `V·F(b) − b` | DEFINITION |
| (premise) | A mixed profile is an equilibrium iff every bid in each support earns that rival's maximum (indifference characterisation) | NAMED PREMISE |
| `uniformCDF` | Uniform distribution function on `[0, V]` | DEFINITION |
| `sym_indifferent`, `sym_no_better` | Against uniform bids on `[0, V]`, every bid in `[0, V]` earns `0` and none earns more: a symmetric equilibrium | BRIDGE (Baye–Kovenock–de Vries 1996) |
| `sym_expected_gift`, `sym_full_dissipation` | Each expected gift is `V/2`; together `V`: full dissipation of the prize | BRIDGE (Baye–Kovenock–de Vries 1996) |
| (premise) | The poorer rival can give at most `W`, `0 < W < V`; ties at the cap go to the richer | NAMED PREMISE |
| `richCDFbelow`, `poorCDF` | Candidate strategies: richer uniform density `1/V` on `[0, W)` plus atom `1 − W/V` at `W`; poorer atom `1 − W/V` at `0` plus density `1/V` on `(0, W]` | DEFINITION |
| `cap_poor_indifferent` | Every bid in `[0, W]` earns the poorer rival `0` | CONDITIONAL |
| `cap_rich_indifferent`, `cap_rich_no_better` | Every bid in `[0, W]` earns the richer rival `V − W`, and no bid earns more | CONDITIONAL |
| `poorWinProb`, `poor_above` | Win probability of the poorer rival as an integral; its integrand is the chance the poorer bids above `b` | DEFINITION |
| `cap_poor_win_prob` | The poorer rival wins with probability exactly `W²/(2V²)`; the richer with `1 − W²/(2V²)` | BRIDGE (Che–Gale 1998 [verify]) |
| `cap_expected_gifts` | Expected gifts `W − W²/(2V)` (richer) and `W²/(2V)` (poorer); total `W` | BRIDGE (Che–Gale 1998 [verify]) |
| `cap_symmetric_limit` | At `W = V` the poorer wins with probability `1/2` | PROVED |
| (reading) | Potlatch rivalry turned wealth into rank, and a cap on one side's giving hands rank to the other | THESIS |

Correction to the requested formula: in this model the richer rival wins with probability
`1 − W²/(2V²)`, not `1 − W/(2V)`. Uniqueness of the capped equilibrium is not proved.

## 3. The kula ring as a cyclic code (`Kula.lean`)

`n` partners on a cycle (`ZMod n`); necklaces pass to `i + 1`, armshells to `i − 1`; a valuable
received must be passed on; each partner starts with one of each.

| Declaration | Statement | Label |
|---|---|---|
| `necklace`, `armshell` | Position after `t` steps of the valuable that started at `j` | DEFINITION |
| `necklace_holders`, `armshell_holders` | At every time each partner holds exactly one necklace and one armshell | PROVED |
| `cast_eq_iff_val` | A step count below `n` is fixed by its residue (standard `ZMod` fact) | BRIDGE |
| `necklace_visits_once`, `armshell_visits_once` | In `n` steps each valuable is held by each partner exactly once: a fraction `1/n` of the time | PROVED |
| `necklace_reaches_all` | Every necklace reaches every partner | PROVED |
| `no_accumulation_iff_bijective` | For any passing rule `f` on a finite set, nobody gains or loses valuables iff `f` is a bijection | PROVED-WEAKER |
| `two_way_on_each_edge` | On each edge `{i, i+1}` necklaces go one way and armshells the other | PROVED |
| `partners_card` | For `n ≥ 3` each partner has exactly two partners | PROVED |
| `ring_connected` | Every partner is linked to every other by a chain of edges | PROVED |
| (reading) | The ring binds island communities through partnership rather than trade | THESIS |

`no_accumulation_iff_bijective` is weaker than the requested uniqueness: "must pass on" plus no
accumulation forces a bijection, and the ring is one that reaches everyone; that every such
bijection is a single `n`-cycle, and so a relabelling of the ring, is not proved.

## 4. Generalised versus balanced reciprocity (`Reciprocity.lean`)

A person gives `g` at cost `c` to someone whose closest shared ancestor is `j + 1` generations up
(the segment level of `Anthro/Legibility/Segmentary.lean`); a return comes with discount `δ` and
probability `ρ^j`.

| Declaration | Statement | Label |
|---|---|---|
| (premise) | The chance an open debt is honoured shrinks by the factor `ρ ∈ (0, 1)` per level of distance | NAMED PREMISE |
| `GivesFreely` | Gives without asking for immediate return iff `c ≤ δ·ρ^j·g` | DEFINITION |
| `generous_anti` | Generosity at distance `j'` implies generosity at every `j ≤ j'` | CONDITIONAL |
| `generous_iff_log` | Exactly: gives freely iff `j ≤ log(c/(δg))/log ρ` | CONDITIONAL |
| `generous_circle_card` | In a uniform tree with `b` children per node, the level-`J` circle has `b^J` persons (from `card_uniform_group`) | BRIDGE (Segmentary) |
| `witness` | `δ = 1, ρ = 1/2, g = 8, c = 1`: free giving at distance 3, not 4 | ILLUSTRATION |
| (reading) | Sahlins's sectors of reciprocity track lineage distance | THESIS |

## Label counts

Counted by table row: PROVED 15 · PROVED-WEAKER 1 · BRIDGE 6 · CONDITIONAL 4 · NAMED PREMISE 3 ·
DEFINITION 10 · ILLUSTRATION 1 · THESIS 4
