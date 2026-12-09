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

Sections 5 to 9 take the other side of the anchor. A credible threat to play the negative-sum
game wins the zero-sum division without playing it. But threats are made credible by commitment
devices, and commitments lock in: when both sides hold them, the negative-sum game is played
after all (credible threats, Sun Tzu, Clausewitz, the lock-in trap, the rising and the ruling
power, and Schelling's strategy of conflict).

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
  `balanced_iff_deters`, `equal_defenders_winning` and `Threats.detach_flips_iff`.
- **Two parties, scalars, clocked periods.** Each model is pairwise, compresses mobilisation,
  alliances and domestic politics into scalars `p` and `c`, and (§3) runs in discrete periods with
  a constant discount factor. These are low-dimensional proxies for a high-dimensional process.
- **Sections 5 to 9.** Schelling's games and chicken give each side one chooser with fixed
  payoffs; here the choosers are leaders. Backing-down costs `b`, reputations and hostages are
  costs to a leader (standing with his own coalition), not to a country, and the lock-in of §7 is
  read as leaders bound by commitments made to their own supporters (THESIS). §8 and the hostage
  engine of §9 run in clocked periods with a constant `δ`, and §6 states best responses rather
  than deriving them.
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

## 5. Credible threats and winning without fighting (`Threats`)

T. C. Schelling, *The Strategy of Conflict* (1960) and *Arms and Influence* (1966) [verify];
Sun Tzu, *The Art of War*, trans. L. Giles (1910) [verify]. NAMED PREMISE: the split is the Nash
bargaining solution with disagreement payoffs `d₁, d₂`; a credible threat replaces the status quo
`(s₁, s₂)` with the war payoffs `(p - c₁, 1 - p - c₂)`.

| Declaration | Statement in words | Label |
|---|---|---|
| `nashShare` | Leader 1's Nash share `(1 + d₁ - d₂)/2` | DEFINITION |
| `nash_share` | It maximises the Nash product | PROVED |
| `threat_shift` | A credible threat moves the split by exactly half the change in `d₁ - d₂` | PROVED |
| `threat_no_war` | With `c₁ + c₂ > 0` the Nash split at the war disagreement point gives each leader strictly more than war (no path of play is modelled) | PROVED |
| `commitment_takes_range` | Leader 2 accepts `x` iff `x ≤ p + c₂`, and `(p + c₂) - (p - c₁) = c₁ + c₂`; no first move is modelled | ILLUSTRATION (algebra) |
| `win_without_fighting` | Taking by threat the prize that victory brings beats winning it by war by exactly `c₁` | ILLUSTRATION (algebra) |
| `detach_ally_shift` | Removing ally `j` from the coalition against `i` lowers the opposing total by exactly `x j` | PROVED |
| `detach_flips_iff` | The leader of `i`, deterred by the full coalition, attacks once `j` is detached iff `others i - x j < x i ≤ others i` (link to §4a) | PROVED |
| `Separating` | A show of strength separates the types | DEFINITION |
| `deception_pays_iff` | Feigning strength pays the weak type iff the concession exceeds its cost | ILLUSTRATION (algebra) |
| `separating_iff` | When the strong type signals, the profile separates iff deception does not pay: deception pays only where signals fail to separate | ILLUSTRATION (unfolding) |

## 6. Escalation and the political object (`Escalation`)

C. von Clausewitz, *On War*, trans. J. J. Graham (1873) [verify], book I (the tendency to the
extreme; war as the continuation of policy) and book VII (the culminating point of the attack).

| Declaration | Statement in words | Label |
|---|---|---|
| `no_escalation_equilibrium` | If each side's best response is the other's effort plus `m > 0`, there is no finite equilibrium | PROVED |
| `escalation_unbounded` | Alternating best responses exceed every bound | PROVED |
| `effort_beyond_object` | With value `V ≥ 0` and success probability in `[0,1]`, any effort `e > V` does worse than no effort | PROVED |
| `advance` | The attacker's payoff from advancing to depth `d`, with strength falling at rate `a` | DEFINITION |
| `culminating_point` | `d* = (s₀ - σ)/a` maximises it, with `U(d*) - U(d) = a(d - d*)²/2` | PROVED |
| `advance_beyond_lowers` | Beyond `d*`, advancing further strictly lowers the payoff | PROVED |

## 7. The lock-in trap (`Trap`)

After Schelling (1960, 1966) [verify]. THESIS reading (not encoded): the run-up to the First World
War, where mobilisation schedules and public guarantees locked their makers in.

| Declaration | Statement in words | Label |
|---|---|---|
| `u₁`, `u₂`, `SPE` | Chicken with outcomes `W > T > L > X` and an irreversible first move | DEFINITION |
| `spe_iff` | The unique subgame-perfect profile: leader 1 commits, leader 2 yields to a commitment. The first to commit wins | PROVED |
| `crash_worst` | If both commit, each gets `X`, the worst outcome | PROVED |
| `FollowerStands`, `LeaderStands` | Stand-or-back-down with backing-down costs `b₁, b₂ ≥ 0` | DEFINITION |
| `war_iff` | War is on the subgame-perfect path iff `b₂ > k₂ - w₂` and `b₁ > k₁ - w₁` | PROVED |
| `one_sided_wins` | If leader 2 is not locked in (`b₂ ≤ k₂ - w₂`) and `k₁ - b₁ < v₁`, then `LeaderStands` and `¬ FollowerStands` | PROVED |
| `chainProb` | War probability `1 - Π(1 - p i)` with `k` independent allied triggers | DEFINITION |
| `chain_prob_succ` | One more ally changes it by exactly `p k·Π_{i<k}(1 - p i)` (identity) | PROVED |
| `chain_strictMono` | It strictly increases if `p k > 0` and every earlier `p i < 1` | PROVED |
| `chain_ge_each` | With every `p i ∈ [0,1]`, it is at least each ally's `p j` | PROVED |
| `preempt_dominant_iff` | Striking first is strictly dominant iff `0 < f` and `P - w < f` (Schelling 1960, ch. 9 [verify]) | PROVED |
| `preempt_trap` | If `w < P` and `P - w < f`, then `P < w + f` and `w - f < w` (that both then strike, each getting `w < P`, is the reading) | PROVED |

## 8. The rising and the ruling power (`PowerTransition`)

Thucydides 1.23, trans. R. Crawley (1874) [verify]; the name "Thucydides trap" is from G. Allison,
*Destined for War* (2017) [verify]. Extends §3. The ruler's power `p_t` falls by `Δ` a period;
a promise device lets the rising leader guarantee `κ ≥ 0` a period; accepting decline costs the
ruler `b ≥ 0` in that period. NAMED PREMISE: the one-step-ahead comparison of §3, period by
period. THESIS (not encoded): Allison's count that most historical cases of this kind ended in war.

| Declaration | Statement in words | Label |
|---|---|---|
| `PrefersWar` | The ruler prefers war in a period | DEFINITION |
| `war_iff` | Iff `(1 - δ)(1 - p_t + c₁) < δ(Δ - κ) + (1 - δ)b` | PROVED |
| `war_mono_speed` | With `δ ≥ 0`, war at speed `Δ` implies war at every faster speed | PROVED |
| `war_mono_cost` | War at cost `b` implies war at every larger cost (`δ < 1`) | PROVED |
| `slow_transition_peace` | With `T > 0`, `p' ≤ p` and `δ < 1`: spread over `T` periods, if the condition holds at the start it holds in every period | PROVED |
| `exists_slow_enough` | If `(1 - δ)b < (1 - δ)(1 - p + c₁)`, `δ > 0` and `κ ≥ 0`, some `T > 0` makes the opening condition hold (with `slow_transition_peace`, peace in every period) | PROVED |
| `escape_iff` | With `δ > 0`, a promise device keeps the peace iff `κ ≥ Δ - ((1 - δ)(1 - p_t + c₁) - (1 - δ)b)/δ` | PROVED |

## 9. The strategy of conflict (`Conflict`)

T. C. Schelling, *The Strategy of Conflict* (1960) [verify].

| Declaration | Statement in words | Label |
|---|---|---|
| `Concedes` | The opponent concedes iff `-C ≥ -π·Lw` | DEFINITION |
| `concedes_iff` | Iff `C ≤ π·Lw` | DEFINITION (unfolding) |
| `minimal_risk` | With `Lw > 0`: concedes iff `C/Lw ≤ π`, and `C/Lw < 1` iff `C < Lw` | DEFINITION (unfolding) |
| `burn_bridges_gain` | Removing one's own option to yield turns `L` into `W` (§7a; the one-sided commitment of `one_sided_wins`, §7b, is the same device). Payoff comparisons only; the removal is not modelled as a game | ILLUSTRATION |
| `both_burn` | If both remove it, each gets `X`, the worst outcome (restates `crash_worst`) | ILLUSTRATION |
| `concede_to_reputation_iff` | With `G + Lw > 0`, facing a committed type with probability `ρ`, the opponent concedes iff `ρ ≥ (G + C)/(G + Lw)` | PROVED |
| `reputation_threshold_lt_one` | With `G + Lw > 0`, that threshold is below `1` iff `C < Lw` | PROVED |
| `hostage` | Keep-or-break problem on `Enforcement.Reputation`: keep `c`, or break once for `c + g - h` | DEFINITION |
| `hostage_iff` | With `c ≥ 0` and `0 ≤ δ < 1`, cooperation is optimal over every plan iff `(1 - δ)(g - h) ≤ δc` | PROVED |
| `hostage_one_shot` | With `c ≥ 0`, one-shot (`δ = 0`): iff `g ≤ h` | PROVED |
| `mutual_hostages_iff` | With `c₁, c₂ ≥ 0` and `0 ≤ δ < 1`, hostages on both sides: both keep iff both conditions hold. Honour-culture analogue: `Unification.Anthro.PoliticalEconomy.HonourCulture.honour_equilibrium_exists_iff` (not imported) | PROVED |
| `tacit_gain` | Using `Signalling.Games.FocalPoints.code_value`: a shared salient division agrees with probability `1`; without one, `1/N`; the gain is exactly `1 - 1/N` | PROVED |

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
- Threats (§5): the Nash bargaining solution is a premise; the costly-signal model has two types.
- Clausewitz (§6): best responses and the strength schedule are stated, not derived.
- Trap (§7): chicken has perfect information and one move each; chain-ganging assumes independent
  triggers.
- Thucydides (§8): the one-step-ahead comparison is a premise, not a dynamic equilibrium. The
  historical case count is THESIS and is not encoded.
- Schelling (§9c): the committed type is stated directly. The sequential-equilibrium construction
  of Kreps and Wilson (1982) [verify] is not on this branch, so the threshold is not derived from it.
- Burning bridges (§9b): the removal of an option is not modelled as a game; only the payoff
  comparisons are proved.
- Mutual hostages (§9d): the link to the honour-culture module is by cross-reference, not import.
- Citations marked `[verify]` have not been checked against the primary source.
