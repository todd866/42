# Assemblies: councils, voting and sortition

Lean: `lean/Anthro/Assemblies/` (aggregator `Anthro.Assemblies`). Stylised models of collective
decision. Members vote, are drawn by lot or pool harvests; no council, assembly or group acts as a
unitary agent. Readings about real assemblies are THESIS.

Sources:

- D. Black (1948), "On the rationale of group decision-making", *Journal of Political Economy*
  56(1):23–34, doi 10.1086/256633.
- M. D. Sahlins (1963), "Poor man, rich man, big-man, chief: political types in Melanesia and
  Polynesia", *Comparative Studies in Society and History* 5(3):285–303,
  doi 10.1017/S0010417500001729; M. D. Sahlins (1972), *Stone Age Economics*, Chicago:
  Aldine–Atherton.

Related: the Condorcet jury theorem computes the same binomial majority tail as
`Council.passProb` and `Sortition.rightProb`. It is formalised on the `economics3` branch
(`FortyTwo.Economics.Condorcet`), not in this tree; the link is cited, not imported, so
monotonicity in assembly size is not proved here.

## 1. Consensus versus majority (`Council.lean`)

A council of `n` votes on proposals to change the status quo; a proposal passes under threshold
`q` iff at least `q` members support it. Unanimity is `q = n`, simple majority `q = n/2 + 1`.

| Declaration | Statement | Label |
|---|---|---|
| `Passes` | Support of at least `q` members | DEFINITION |
| `passes_antitone` | A proposal passing at a higher threshold passes at a lower one | PROVED |
| `unanimity_subset_majority` | For `n ≥ 1`, every change feasible under unanimity is feasible under majority | PROVED |
| `status_quo_gap_iff` | For `n ≥ 1`, some proposal passes under majority and fails under unanimity iff `n ≥ 3` | PROVED |
| `expectedPassed` | Expected number of proposals passed, for any non-negative weights on support profiles | DEFINITION |
| `expected_passed_antitone` | That expectation is antitone in the threshold, for any joint distribution of views | PROVED |
| `passProb` | Pass probability when each member supports independently with probability `π`: the binomial tail from `q` | DEFINITION |
| `iidWeight` | Weight of a support profile `t` under independent support: `∏ (π or 1-π)` | DEFINITION |
| `iidWeight_eq` | That weight equals `π^#t·(1-π)^(n-#t)` | PROVED |
| `passProb_eq` | Under that weighting, the expected number passed for one proposal equals `passProb`: the binomial tail is derived, not assumed | PROVED |
| `passProb_drop` | Raising the threshold from `q` to `q + 1` (`q ≤ n`) lowers it by exactly `C(n,q)·π^q·(1-π)^(n-q)` | PROVED |
| `passProb_strictAnti` | For `0 < π < 1` that drop is strictly positive at every step up to unanimity | PROVED |
| `witness` | Three members, `π = 1/2`: majority `1/2`, unanimity `1/8` | ILLUSTRATION |
| (reading) | Consensus rules entrench the status quo | THESIS |

## 2. The median voter (`MedianVoter.lean`)

| Declaration | Statement | Label |
|---|---|---|
| `SinglePeaked`, `pref`, `CondorcetWinner`, `IsMedian` | Single-peaked utilities on a line; strict-preference counts; weak Condorcet winner; a median of the peaks (any `m` with at least half the peaks on each side; for even `n` it need not be a peak) | DEFINITION |
| `left_prefers`, `right_prefers`, `counts_of_group` | Voters on one side of `m` prefer `m` to any policy beyond it; counting bounds | PROVED |
| `median_exists` | For `n ≥ 1`, some peak is a median. (With `median_condorcet`, under `SinglePeaked` a weak Condorcet winner exists.) | PROVED |
| `median_condorcet` | Under `SinglePeaked`, any `m` with `IsMedian` is a weak Condorcet winner | BRIDGE (Black 1948) |
| `median_beats_strictly` | With `n` odd, a strict majority prefers the median peak to every other policy | BRIDGE (Black 1948) |
| `median_unique` | With `n` odd, it is the only Condorcet winner | BRIDGE (Black 1948) |
| `absLoss_singlePeaked` | Distance-loss utilities are single-peaked | PROVED |
| `witness` | Peaks `0, 1, 5`: `1` is the unique Condorcet winner | ILLUSTRATION |
| (reading) | Councils whose members' views lie on one line settle on the middle view | THESIS |

## 3. Sortition (`Sortition.lean`)

An assembly of `2r + 1` is drawn by lot; a fraction `p > 1/2` of the population holds view A.

| Declaration | Statement | Label |
|---|---|---|
| (premise) | Members' views are independent draws, each A with probability `p` | NAMED PREMISE |
| `wrongProb`, `rightProb` | Probability that the assembly's majority differs from / matches the population's; `rightProb` is `Council.passProb` at threshold `r + 1` of `2r + 1`, derived from independent views by `Council.passProb_eq` | DEFINITION |
| `wrong_add_right` | They add to `1` | BRIDGE (binomial theorem) |
| `term_le` | For `j ≤ r`, `p^j(1-p)^(2r+1-j) ≤ p^r(1-p)^(r+1)` | PROVED |
| `wrong_le` | For `1/2 ≤ p ≤ 1`: mismatch probability at most `(1-p)·(4p(1-p))^r` | PROVED |
| `four_pq` | For `1/2 < p < 1`: `0 < 4p(1-p) < 1` | PROVED |
| `size_suffices` | For `1/2 < p < 1`, `ε > 0`: any `r ≥ log(ε/(1-p))/log(4p(1-p))` gives mismatch probability at most `ε` | PROVED |
| `exists_size` | For `1/2 < p < 1`, `ε > 0`: some size meets the target | PROVED |
| `minHalf`, `minHalf_spec` | The least size meeting the target, and its defining property | DEFINITION |
| `minHalf_le` | The least `r` is at most `⌈log(ε/(1-p))/log(4p(1-p))⌉`. Not proved: equality with that ceiling, or that every `r` strictly between the least and the ceiling meets the target | PROVED-WEAKER |
| `witness` | Three members, `p = 3/4`: mismatch `5/32`, bound `3/16` | ILLUSTRATION |
| (reading) | A lot-drawn assembly represents the population's majority view | THESIS |

Divergence: only odd assemblies and `p > 1/2` are treated. The least size meeting the target
exists and is bounded above explicitly, but has no closed form here. Nothing in this folder shows
that every larger size also meets the target (that needs accuracy to rise with size, the Condorcet
jury theorem, which is cited, not imported); only sizes from the explicit bound upward are proved
to meet it. The bound is elementary (each term
against the middle term, and `∑_{j ≤ r} C(2r+1, j) = 4^r`), not Hoeffding's.

## 4. Redistribution as insurance (`Insurance.lean`)

Builds on `Anthro/Legibility/BigMan.lean`. `a = (ρ/2)·σ²` is the risk premium of farming alone.

| Declaration | Statement | Label |
|---|---|---|
| (premise) | Households rank incomes by `mean − (ρ/2)·variance` (`BigMan.certEquiv`) | NAMED PREMISE |
| `pooling_divides_variance` | With no share kept, pooling `n` independent harvests cuts each household's variance from `σ²` to `σ²/n` | BRIDGE (BigMan) |
| `sustainable_iff_gain` | Restatement of `BigMan.redistribution_preferred_iff`: a share is sustainable iff the insurance gain `a·(1 − (1−s)²/n)` exceeds the mean income kept, `s·μ` | BRIDGE (BigMan) |
| `sustainable_iff_size` | For `n ≥ 1`, if `s·μ < a`: sustainable iff `n > a·(1−s)²/(a − s·μ)` | PROVED |
| `unsustainable_of_ge` | For `ρ, σ² ≥ 0`, if `s·μ ≥ a`: never sustainable, whatever `n` | PROVED |
| `sustainable_mono` | For `ρ ≥ 0`, `σ² ≥ 0` and `n ≥ 1`: sustainability at `n` implies sustainability at every `n' ≥ n` | PROVED |
| `witness` | `ρ = 1/2, σ² = 20, μ = 10, s = 1/10`: sustainable with two households, not one | ILLUSTRATION |
| (reading) | Chiefly redistribution persisted because it insured households; like a gift's open balance (`Anthro/Gifts/GiftExchange.lean`, linked in prose only), the share is kept up by what it secures | THESIS |

## Label counts

Counted by table row: PROVED 19 · PROVED-WEAKER 1 · BRIDGE 6 · NAMED PREMISE 2 · DEFINITION 7 ·
ILLUSTRATION 4 · THESIS 4
