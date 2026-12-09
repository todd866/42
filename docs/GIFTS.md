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
  88(3):643–651 [verify]; related work on caps, not the source of the one-sided cap result here.
- B. Malinowski (1922), *Argonauts of the Western Pacific*, London: Routledge.
- M. D. Sahlins (1972), *Stone Age Economics*, Chicago: Aldine–Atherton, ch. 5.

## 1. Gift and counter-gift (`GiftExchange.lean`)

Two persons alternate gifts. A gift costs the giver `c` and is worth `g` to the receiver; the
counter-gift is due next period (the window), and failing it ends the relationship. Discount
`δ ∈ [0, 1)`. The balance is the running sum of net transfers.

| Declaration | Statement | Label |
|---|---|---|
| `debtor_stream_hasSum` | Honouring every obligation, from just after receiving, is worth `(δg − c)/(1 − δ²)` | PROVED |
| `honourValue` | That value | DEFINITION |
| `reciprocity_sustained_iff` | Honouring is weakly better than walking away (`0`) iff `c ≤ δ·g` | PROVED |
| `reciprocity_strict_iff` | Strictly better iff `c < δ·g` | PROVED |
| `balance`, `alt1`, `alt2` | Balance owed to person 1 as `∑ (x k − y k)`; alternating gift streams | DEFINITION |
| `alt_step` | Net transfer in period `k` of an alternating stream is `(−1)^k·v k` | PROVED |
| `escalating_open`, `escalating_ne_zero` | If gifts are positive and each exceeds the one before, after every gift the balance is nonzero, with alternating sign and size at most the last gift | PROVED |
| `equal_returns_close` | If every return equals the gift, the balance is `0` after every second period | PROVED |
| `market_balance_zero` | If each period's transfers are matched by equal ones (immediate equivalent return), the balance is always `0` | PROVED |
| `creditorStake` | Stake in a particular partner: `δ·B` | DEFINITION |
| `stake_ne_zero_iff` | For `δ > 0`, the stake is nonzero iff the account is open | PROVED |
| `gift_stake_open` | With escalating gifts, after every gift someone has a nonzero stake in the partner | PROVED |
| `market_no_stake` | Under market exchange no one ever has a stake in the particular partner | PROVED |
| (reading) | "A gift is a debt that keeps the relationship alive": exactly, returns larger than the gift keep an open balance after every gift; equal returns close it every second period; market exchange never opens it; and only an open balance gives a stake in meeting that partner again | THESIS |

## 2. Potlatch as competitive giving (`Potlatch.lean`)

Two rivals give away wealth for a status prize `V > 0`; the larger gift wins and both gifts are
spent: an all-pay auction.

| Declaration | Statement | Label |
|---|---|---|
| `payoff` | Payoff of bid `b` against opponent distribution `F`: `V·F(b) − b` | DEFINITION |
| (premise) | A mixed profile is an equilibrium iff every bid in each support earns that rival's maximum (indifference characterisation) | NAMED PREMISE |
| `uniformCDF` | Uniform distribution function on `[0, V]` | DEFINITION |
| `sym_indifferent`, `sym_no_better` | Against uniform bids on `[0, V]`, every bid in `[0, V]` earns `0` and no bid `b ≥ 0` earns more: a symmetric equilibrium | BRIDGE (Baye–Kovenock–de Vries 1996) |
| `sym_expected_gift`, `sym_full_dissipation` | Each expected gift is `V/2`; together `V`: full dissipation of the prize | BRIDGE (Baye–Kovenock–de Vries 1996) |
| (premise) | The poorer rival can give at most `W`, `0 < W < V`; all ties go to the richer rival | NAMED PREMISE |
| `richCDFbelow`, `poorCDF` | Candidate strategies: richer density `1/V` on `[0, W)` plus atom `1 − W/V` at `W`; poorer atom `1 − W/V` at `0` plus density `1/V` on `(0, W]` | DEFINITION |
| `cap_poor_indifferent` | Every bid in `[0, W]` earns the poorer rival `0` | CONDITIONAL |
| `cap_rich_indifferent`, `cap_rich_no_better` | Every bid in `[0, W]` earns the richer rival `V − W`, and no bid `b ≥ 0` earns more | CONDITIONAL |
| `poorWinProb` | Poorer rival's win probability: `∫₀^W (1/V)(1 − poorCDF b) db` | DEFINITION |
| `poor_above` | On `[0, W]`, the chance the poorer bids above `b` is `(W − b)/V` | PROVED |
| `cap_poor_win_prob` | The poorer rival wins with probability exactly `W²/(2V²)` | PROVED |
| `cap_rich_win_prob` | `1 − poorWinProb V W = 1 − W²/(2V²)`; this complement is the richer rival's win probability because no bid beats the richer atom at `W` and ties elsewhere have probability `0` (a reading of `poorWinProb`, not proved) | PROVED |
| `naive_poor_win` | `∫₀^W (1/W)(b/V) db = W/(2V)`: uniform bids on `[0, W]` against uniform bids on `[0, V]` give the poorer this win probability, the source of `1 − W/(2V)` | ILLUSTRATION |
| `naive_not_equilibrium` | Against uniform bids on `[0, W]`, a bid `b > W` earns `V − b`, strictly less than the `V − W` earned by bidding `W` | PROVED |
| `cap_poor_win_prob` | The poorer rival wins with probability exactly `W²/(2V²)`; the richer with `1 − W²/(2V²)`, not `1 − W/(2V)` | PROVED-WEAKER |
| `naive_poor_win` | Uniform bids on `[0, W]` against uniform bids on `[0, V]` give the poorer `W/(2V)`: the source of `1 − W/(2V)`, not an equilibrium | ILLUSTRATION |
| `cap_expected_gifts` | Expected gifts `W − W²/(2V)` (richer) and `W²/(2V)` (poorer); their sum is `W` | PROVED |
| `cap_symmetric_limit` | At `W = V` the poorer wins with probability `1/2` | PROVED |
| (reading) | Potlatch rivalry turned wealth into rank, and a cap on one side's giving hands rank to the other | THESIS |

Divergence: the formula `1 − W/(2V)` does not hold in this model. It is what the pairing
of uniform bids on `[0, W]` with uniform bids on `[0, V]` gives, but that pairing is not an
equilibrium: against it, any bid `b ∈ (W, V]` earns the richer `V − b < V − W`
(`naive_not_equilibrium`). In the capped profile the poorer wins with probability `W²/(2V²)`
(`cap_poor_win_prob`), so the richer wins with `1 − W²/(2V²)` (`cap_rich_win_prob`, read through
the atom at `W`). Uniqueness of the capped equilibrium is not proved.

## 3. The kula ring as a cyclic code (`Kula.lean`)

`n` partners on a cycle (`ZMod n`); necklaces pass to `i + 1`, armshells to `i − 1`; a valuable
received must be passed on; each partner starts with one of each.

| Declaration | Statement | Label |
|---|---|---|
| `necklace`, `armshell` | Position after `t` steps of the valuable that started at `j` | DEFINITION |
| `necklace_holders`, `armshell_holders` | At every time each partner holds exactly one necklace and one armshell | PROVED |
| `cast_eq_iff_val` | A step count below `n` is fixed by its residue (`ZMod` lemma) | PROVED |
| `necklace_visits_once`, `armshell_visits_once` | In `n` steps each valuable is held by each partner exactly once: a fraction `1/n` of the time | PROVED |
| `necklace_reaches_all` | Every necklace reaches every partner within `n` steps | PROVED |
| `no_accumulation_iff_bijective` | For any passing rule `f` on a finite set, nobody gains or loses valuables iff `f` is a bijection | PROVED-WEAKER |
| `twoPairs`, `twoPairs_counterexample` | Two pairs exchanging only with each other: a bijection on four partners, no accumulation, but partner `0`'s valuable never reaches partner `2` | ILLUSTRATION |
| `two_way_on_each_edge` | On each edge `{i, i+1}` necklaces go one way and armshells the other | DEFINITION |
| `partners_card` | For `n ≥ 3` each partner has exactly two partners | PROVED |
| (reading) | The ring binds island communities through partnership rather than trade | THESIS |

Divergence: uniqueness does not hold as first posed. "Must pass on" plus no accumulation
forces only a bijection (`no_accumulation_iff_bijective`), and `twoPairs_counterexample` is a
bijection that is not a ring. Adding "every valuable reaches everyone" makes the rule a single
`n`-cycle, and so a relabelling of the ring: proved in `Anthro/Cities/KulaCycle.lean`
(`ring_relabelling`, see `docs/CITIES.md`).

## 4. Generalised versus balanced reciprocity (`Reciprocity.lean`)

A person gives `g` at cost `c` to someone at distance `j`: their closest shared ancestor is `j + 1`
generations up (the convention of `Anthro/Legibility/Segmentary.lean`). A return comes with
discount `δ` and probability `ρ^j`.

| Declaration | Statement | Label |
|---|---|---|
| (premise) | The chance an open debt is honoured shrinks by the factor `ρ ∈ (0, 1)` per level of distance | NAMED PREMISE |
| `GivesFreely` | Gives without asking for immediate return iff `c ≤ δ·ρ^j·g` | DEFINITION |
| `generous_anti` | Generosity at distance `j'` implies generosity at every `j ≤ j'` | CONDITIONAL |
| `generous_iff_log` | Exactly: gives freely iff `j ≤ log(c/(δg))/log ρ` | CONDITIONAL |
| `freeCircle` | The persons a person gives to freely | DEFINITION |
| `freeCircle_eq_group` | If a person gives freely at distance `J` but not `J + 1`, that circle is exactly the segment whose ancestor is `J + 1` generations up | CONDITIONAL |
| `freeCircle_card` | In a uniform tree with `b` children per node, it has `b^(J+1)` persons, the giver included | CONDITIONAL |
| `witness` | `δ = 1, ρ = 1/2, g = 8, c = 1`: free giving at distance 3, not 4 | ILLUSTRATION |
| (reading) | Sahlins's sectors of reciprocity track lineage distance | THESIS |

## Label counts

Counted by table row: PROVED 21 · PROVED-WEAKER 1 · BRIDGE 2 · CONDITIONAL 6 · NAMED PREMISE 3 ·
DEFINITION 11 · ILLUSTRATION 3 · THESIS 4
