# War: a negative-sum game, and why it is played

Lean modules: `lean/FortyTwo/Law/War/` (imported by `lean/FortyTwo/Law.lean`). Namespace
`FortyTwo.Law.War.*`. All results are kernel-checked with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`); there is no `sorry`, `native_decide` or custom axiom.

**The anchor.** War is a negative-sum game. Two leaders dispute a good of value `1`. A division
gives them shares summing to `1`. Fighting costs them `c₁ + c₂` and destroys `d₁ + d₂` more. The
war payoffs therefore total `1 - (c₁ + c₂) - (d₁ + d₂)`, which is strictly less than any
division gives whenever `c₁ + c₂ + d₁ + d₂ > 0`. Every bargaining-range result follows: if also
each war payoff is below `1`, some division gives each leader strictly more than war. The question
is then why rational persons play a negative-sum game anyway. Three answers
are formalised:
1. private information with incentives to misrepresent;
2. commitment problems under shifting power;
3. indivisibility, which turns out to be a failure of lotteries and side payments.

The statecraft section then gives devices that keep the game from being played: balance,
legitimacy, linkage, triangular diplomacy and ambiguity.

Throughout, leaders and soldiers are persons. No theorem names a real country or episode.
Historical readings are THESIS.

**Labels.** PROVED · PROVED-WEAKER · CONDITIONAL · DEFINITION · ILLUSTRATION · NAMED PREMISE ·
THESIS · BRIDGE (a classical result stated faithfully). `[verify]` marks citation details not
checked against the source.

**Sibling material.** Coalitions against an aspiring dominant, and the coordination premise:
`Anthro.Power.ReverseDominance` (`stable_winning_iff`, `egalitarian_iff`). Domestic coalitions
(selectorate theory) are not formalised in these modules.

## Where this runs counter to the program's ontology

- **States as unitary actors.** Fearon's rationalist framework, and Powell's commitment model
  after it, treats states as unitary bargaining actors: one payoff, one cost of war, one
  probability of victory per side. In this library persons act. The faithful reading of every
  model below is bargaining between *leaders*, each of whom answers to a selectorate, and war's
  negative sum falls largely on people who do not choose it: soldiers, taxpayers, civilians. The
  source of that correction is B. Bueno de Mesquita, A. Smith, R. M. Siverson and J. D. Morrow,
  *The Logic of Political Survival* (MIT Press, 2003): leaders choose war and peace to keep their
  winning coalition, so the cost that enters a leader's calculation need not be the cost the
  population bears. That gap is THESIS here. The theorems put `c` and `d` in the leaders' payoffs
  and do not model who else pays. One consequence the models do carry: the bargaining range of
  `Bargaining.peace_iff` has width `c₁ + c₂`, so the less of war's cost a leader bears, the
  narrower the range (a reading of the definition, not a separate theorem).
- **No theorem makes a state an agent.** Every index `i`, `P`, `A`, `B` labels a capability or a
  payoff. One definition, `Balance.Attacks` ("power `i` attacks"), is named for an act; it is read
  throughout as "the leader of `i` attacks" and is used in the statements of
  `balanced_iff_deters` and `equal_defenders_winning`.
- **Two parties, scalars, clocked periods.** Each model is pairwise, compresses mobilisation,
  alliances and domestic politics into scalars `p` and `c`, and (§3) runs in discrete periods with
  a constant discount factor. These are low-dimensional proxies for a high-dimensional process.
- **What the framework gets right.** War is inefficient ex post (§0), so a rational explanation
  must say why the bargaining range is not used; private information, commitment problems and
  indivisibility are where it must look. That argument survives the move from states to leaders.

---

## 0. War is negative-sum (`NegativeSum`)

| Declaration | Statement in words | Label |
|---|---|---|
| `war_total` | War payoffs `p - c₁ - d₁` and `1 - p - c₂ - d₂` total `1 - (c₁+c₂) - (d₁+d₂)` | PROVED |
| `negative_sum` | If `c₁ + c₂ + d₁ + d₂ > 0`, the war total is strictly less than any division's | PROVED |
| `range_of_negative_sum` | If `w₁ + w₂ < 1`, `w₁ < 1` and `w₂ < 1`, some `x ∈ [0,1]` has `w₁ < x` and `w₂ < 1-x` | PROVED |
| `fearon_from_negative_sum` | Fearon's bargaining range follows (`0 ≤ p ≤ 1`, `c₁, c₂ > 0`, no destruction) | PROVED |
| `range_with_destruction` | Likewise with `0 ≤ p ≤ 1`, `c₁ + d₁ > 0` and `c₂ + d₂ > 0` | PROVED |

## 1. The bargaining range and indivisibility (`Bargaining`)

J. D. Fearon (1995), "Rationalist Explanations for War", *International Organization* 49(3),
379–414 [verify]. NAMED PREMISE: leaders are risk-neutral.

| Declaration | Statement in words | Label |
|---|---|---|
| `PeaceIn` | Both weakly prefer split `x` to war | DEFINITION |
| `peace_iff` | Both weakly prefer `x` to war iff `p - c₁ ≤ x ≤ p + c₂` | DEFINITION (unfolding) |
| `bargaining_range_nonempty` | With `0 ≤ p ≤ 1` and `c₁, c₂ > 0` some split in `[0,1]` beats war strictly for both | PROVED (cf. Fearon 1995; risk-neutral, linear case) |
| `indivisible_empty_iff` | With `0 ≤ p ≤ 1`, `c₁, c₂ ≥ 0` and allocations `0` or `1` only, no allocation is weakly preferred to war by both iff `c₁ < p < 1 - c₂` | PROVED |
| `indivisible_can_fail` | That happens with positive costs (`p = 1/2`, `c₁ = c₂ = 1/10`) | PROVED |
| `lottery_restores` | A lottery giving the good to leader 1 with probability `p` beats war for both | PROVED |
| `side_payment_restores` | Giving the good to leader 1 against a payment `1 - p` does the same | PROVED |

THESIS: "indivisibility" as a cause of war is a failure of lotteries and side payments, not a
property of the good.

## 2. Private information (`PrivateInfo`)

Leader 1 makes a take-it-or-leave-it demand `x`. Leader 2's cost of war is private: `c_H` with
probability `q`, `c_L < c_H` otherwise, with `0 < q < 1`. Leader 2 accepts iff `x ≤ p + c₂`.

| Declaration | Statement in words | Label |
|---|---|---|
| `payoff`, `warProb` | Leader 1's expected payoff and the war probability from demand `x` | DEFINITION |
| `payoff_safe`, `payoff_risky` | The safe demand `p + c_L` earns `p + c_L`; the risky demand `p + c_H` earns `q(p+c_H) + (1-q)(p-c₁)` | PROVED |
| `payoff_le_max` | No demand beats the better of the two | PROVED |
| `risky_better_iff` | Risky beats safe iff `(1-q)(c_L + c₁) < q(c_H - c_L)` | PROVED |
| `optimal_war_iff` | With `0 < q < 1`, `c₁, c_L ≥ 0`, `c_L < c_H`: every optimal demand carries positive war probability iff that risk–return condition holds | PROVED |
| `bluff_pays` | `1 - (p + c_H) < 1 - (p + c_L)` when `c_L < c_H` (reading as an incentive to misrepresent: THESIS) | ILLUSTRATION (algebra) |

## 3. Commitment problems (`Commitment`)

After Fearon (1995) and R. Powell (2006), "War as a Commitment Problem", *International
Organization* 60(1) [verify]. Power shifts from `p` today to `p' ≤ p` from tomorrow. A war fought
today settles things for good. NAMED PREMISE: after the shift the rising leader makes the offers
and gives the declining leader exactly his war value at `p'`.

| Declaration | Statement in words | Label |
|---|---|---|
| `PeaceWith` | Both weakly prefer peace with split `x` today to war | DEFINITION |
| `peaceWith_iff` | The same, cleared of the factor `1/(1-δ)` | ILLUSTRATION (algebra) |
| `peace_iff` | Some split in `[0,1]` keeps the peace iff `δ(p - p') ≤ (1-δ)(1 - p + c₁)` | PROVED |
| `preventive_war_iff` | The declining leader's war value exceeds the most the rising leader can offer iff `δ(p - p') > (1-δ)(1 - p + c₁)` | PROVED |
| `no_shift_no_war` | If `p' = p ≤ 1`, `c₁ ≥ 0` and `δ < 1`, the inequality in `peace_iff` holds | PROVED |

**Divergence from the requested form.** The requested form was `p - p' > (c₁ + c₂)(1-δ)/δ`. In
this model `c₂` does not appear. The binding constraint is that the rising leader cannot give
more than the whole good today; his own participation constraint never binds.

## 4. Statecraft

Stylised readings of ideas discussed in H. Kissinger, *A World Restored* (1957), *Diplomacy*
(1994) and *World Order* (2014) [verify]. The models are not his. The author appears in
citations only.

### 4a. Balance of power (`Balance`)

NAMED PREMISE (coordination): when the leader of one power attacks, the leaders of all the others
combine against it, as in
`ReverseDominance` (whose `stable_winning_iff` gives the conditions under which such a coalition
is stable when joining is costly).

| Declaration | Statement in words | Label |
|---|---|---|
| `others`, `Attacks`, `Balanced` | The others' total; the leader of `i` attacks iff `i` outweighs them; no one outweighs the rest | DEFINITION |
| `balanced_iff_deters` | `Balanced x ↔ ∀ i, ¬ Attacks x i` (deterrence is the coordination premise) | DEFINITION (unfolding) |
| `balanced_iff_half` | Balanced iff no power holds more than half the total | PROVED |
| `pairs_not_deterred` | Three powers of capability `1` are balanced, yet for distinct `i, j, k`, `x i + x j > x k` | PROVED |
| `equal_defenders_winning` | If the others are equal and win in the sense of `ReverseDominance.Winning`, the leader of `i` does not attack | PROVED |

### 4b. Legitimacy (`Legitimacy`)

An order is stable iff no leader's payoff from revising it exceeds the payoff inside it.

| Declaration | Statement in words | Label |
|---|---|---|
| `alloc_iff` | Over a nonempty set, a split of `V` giving each at least its revision value exists iff their revision values sum to at most `V` | PROVED |
| `StableOrder` | `∑ o = V` and `r i ≤ o i` for all `i` | DEFINITION |
| `stable_exists_iff` | With at least one power (`[Nonempty ι]`), an inclusive stable order exists iff `∑ r ≤ V` | PROVED |
| `excluded_stable_iff` | With some power other than `d`, one giving the defeated power `d` nothing exists iff `r d ≤ 0` and `∑_{i≠d} r ≤ V` | PROVED |
| `inclusion_stabilises_iff` | With some power other than `d`, inclusion succeeds where exclusion fails iff `∑ r ≤ V` and (`0 < r d` or `V < ∑_{i≠d} r`) | PROVED |
| `inclusion_stabilises` | In particular, with some power other than `d`, when `0 < r d` and `∑ r ≤ V` | PROVED |

THESIS: the settlement of 1815, which brought the defeated power into the order, is the standard
illustration.

### 4c. Linkage (`Linkage`)

| Declaration | Statement in words | Label |
|---|---|---|
| `Issuewise`, `Bundle` | Acceptance issue by issue; acceptance of the total | DEFINITION |
| `issuewise_imp_bundle` | Bundling never shrinks the bargaining range | PROVED |
| `bundle_only_iff` | Deals only the bundle admits: totals nonnegative and some issue gain negative | DEFINITION (unfolding) |
| `linked_deal_iff` | Each side takes the issue it values at least as much: accepted as a bundle iff `b₁ ≤ a₁` and `a₂ ≤ b₂` | PROVED |
| `linked_deal_fails_issuewise` | Issue by issue it fails whenever `b₁ > 0` or `a₂ > 0` | PROVED |

### 4d. Triangular diplomacy (`Triangle`)

This is an outside-option model stated here, because no shared `OutsideOption` module had landed
on this branch. NAMED PREMISE: pairwise bargains follow the Nash solution, with each side's
disagreement payoff equal to its relationship with the third power.

| Declaration | Statement in words | Label |
|---|---|---|
| `share` | The pivot's Nash share `(S + o_P - o_X)/2` | DEFINITION |
| `nash_split` | It maximises the Nash product | PROVED |
| `pivot_gains_iff` | The pivot gets more than half iff its outside option beats its partner's | PROVED |
| `pivot_edge` | Its edge is `(r_PB - r_AB)/2` | PROVED |
| `pivot_both` | Better related to each than they are to each other, the pivot gains in both bargains | PROVED |

### 4e. Ambiguity (`Ambiguity`)

This is a stated model.
- Under a clear line the challenger takes `h` unopposed below the line. Crossing it gains `g` and
  draws a response with probability `ρ`, at cost `k`.
- Under ambiguity there is no safe zone. Any move, worth `h + g`, draws a response with
  probability `σ`.

| Declaration | Statement in words | Label |
|---|---|---|
| `clearValue`, `ambiguousValue` | The challenger's best values | DEFINITION |
| `ambiguity_better_iff` | With `h > 0` and a line that deters crossing (`(1-ρ)g ≤ ρk`), ambiguity deters better iff `g < σ(g + h + k)` | PROVED |
| `clarity_better_low_sigma` | With `h > 0`, the same red-line condition and `σ(g + h + k) ≤ g`, the clear line deters at least as well | PROVED |

---

## Failures and limits

- Commitment (§3): `c₂` does not enter the preventive-war condition (see the divergence above).
  The post-shift bargaining power of the rising leader is a premise.
- Private information (§2): two types and a take-it-or-leave-it protocol only.
- Balance (§4a): the coordination of defenders is a premise, and balance against singles does
  not deter coalitions.
- Legitimacy (§4b): revision values are taken as given. That exclusion itself raises a power's
  revision value is not modelled.
- Triangle (§4d): the outside-option model is stated here, not imported.
- Citations marked `[verify]` have not been checked against the primary source.
