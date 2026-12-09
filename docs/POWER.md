# Power and conflict in human societies in Lean 4

Lean library: [`lean/Anthro/Power/`](../lean/Anthro/Power/), aggregator
[`lean/Anthro/Power.lean`](../lean/Anthro/Power.lean). Namespaces
`Unification.Anthro.Power` (Lanchester), `Unification.Anthro.Power.ReverseDominance`,
`Unification.Anthro.Power.Asabiya` and `Unification.Anthro.Power.WarAltruism`. Build with
`cd lean && lake build Anthro.Power`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms.

Scope: human societies only. Individuals are the agents throughout: a coalition, a faction or an
empire is a set of individuals, and the decisions in the models are individual decisions.

## Status legend

* **PROVED**: the Lean statement is the claim in the row.
* **PROVED-WEAKER**: a Lean theorem proves part of the claim; the row says what is missing.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case; not a general theorem.
* **BRIDGE**: a classical result, re-proved in Lean in the exact model stated, or an upstream
  result used as given; the source is given.
* **BRIDGE**: a classical result, re-proved here (or taken from upstream), with its source.
  **PROVED** is reserved for statements new to this library.
* **THESIS**: a claim that the mathematics here does not prove.

Model hypotheses that appear as theorem arguments (signs of rates, `0 ≤ q < 1`, and so on) are
part of the statement, not hidden premises. Solutions of differential equations are taken as
given functions satisfying `HasDerivAt` at every time; no existence theorem is used or claimed.

---

## 1. Lanchester's laws (`Lanchester.lean`)

F. W. Lanchester (1916), *Aircraft in Warfare: The Dawn of the Fourth Arm*, Constable, London
[verify edition]. Two groups of fighters, sizes `x`, `y`; each member of `x` removes `a` members
of `y` per unit time, each member of `y` removes `b` of `x`. Square law (aimed fire):
`x' = -b·y`, `y' = -a·x`. Linear law (one-on-one encounters): `x' = -b·x·y`, `y' = -a·x·y`.
The equations are stated as hypotheses on `x`, `y`; the module states Lanchester's laws, it does
not test them against battles.

| Claim | Declaration | Status |
|---|---|---|
| Square law: `a·x(t)² - b·y(t)²` is constant | `square_law_invariant` | BRIDGE |
| Square law: if `y` is eliminated at `T` with `x T ≥ 0`, then `x T = √(x₀² - (b/a)·y₀²)` (`a > 0`) | `square_law_survivors` | BRIDGE |
| Square law: if `a·x₀² > b·y₀²` (`a > 0`, `b ≥ 0`), at every time `x(t)² ≥ x₀² - (b/a)y₀² > 0`, so `x` is never annihilated | `square_law_never_annihilated` | PROVED |
| Square law: if `a·x₀² > b·y₀²` (`a > 0`, `b ≥ 0`), at every time `x(t)² ≥ x₀² - (b/a)y₀² > 0`, so `x` is never annihilated | `square_law_never_annihilated` | BRIDGE |
| Square law winner: with `a, b, x₀, y₀ > 0` and `a·x₀² > b·y₀²`, `y` is eliminated at a finite `T ≥ 0`, `x > 0` on `[0, T]`, and `x T = √(x₀² - (b/a)·y₀²)` | `square_law_winner` | BRIDGE |
| Converse: if `y` is eliminated at some time while `x > 0` (`a > 0`), then `a·x₀² > b·y₀²`; with the row above, the winner condition is an iff | `square_law_winner_converse` | BRIDGE |
| Equal quality (`a = b > 0`): the larger group eliminates the smaller and keeps `√(x₀² - y₀²)` | `square_law_equal_quality` | BRIDGE |
| Against a group `k` times larger the winning condition holds iff `a > k²·b`: numbers count squared | `square_law_size_vs_quality` | BRIDGE |
| Linear law: `a·x(t) - b·y(t)` is constant | `linear_law_invariant` | BRIDGE |
| Linear law: if `a > 0`, `b ≥ 0` and `a·x₀ > b·y₀`, then whenever `y(t) ≥ 0`, `x(t) ≥ x₀ - (b/a)·y₀ > 0` | `linear_law_never_annihilated` | PROVED |
| Linear law: if `y(t) → 0` then `x(t) → x₀ - (b/a)·y₀` | `linear_law_limit` | PROVED |
| Linear law: if `a·x₀ > b·y₀`, then whenever `y(t) ≥ 0`, `x(t) ≥ x₀ - (b/a)·y₀ > 0` | `linear_law_never_annihilated` | BRIDGE |
| Linear law: if `y(t) → 0` then `x(t) → x₀ - (b/a)·y₀` | `linear_law_limit` | BRIDGE |
| Linear-law winner: if `a > 0`, `b ≥ 0`, `a·x₀ > b·y₀` and `y(t) ≥ 0` for `t ≥ 0`, then `y(t) ≤ y₀·e^{-(a·x₀ - b·y₀)t}`, `y → 0` and `x → x₀ - (b/a)·y₀`. Premise: `y` stays nonnegative (assumed, not derived) | `linear_law_winner` | CONDITIONAL |

This is the formal reason group size matters in conflict between groups: under the square law a
group's fighting strength is effectiveness times size squared.

## 2. Reverse dominance hierarchy (`ReverseDominance.lean`)

C. Boehm (1993), "Egalitarian behavior and reverse dominance hierarchy", *Current Anthropology*
34(3):227–254, doi 10.1086/204166; C. Boehm (1999), *Hierarchy in the Forest: The Evolution of
Egalitarian Behavior*, Harvard University Press, doi 10.4159/9780674028449. Stylised model: an
aspiring dominant of strength `E > 0`, `n` subordinates. Coalition members pay `c > 0`; if the
coalition wins nobody is dominated; if it fails everyone loses `g`. The exact minimal size and
the participation game cover **equal strengths only**; for unequal strengths only the first two
results below hold.

| Claim | Declaration | Status |
|---|---|---|
| A coalition suppresses the dominant if its summed strength exceeds his | `Suppresses` | DEFINITION |
| With nonnegative strengths, some coalition can suppress iff all subordinates together can | `exists_suppressing_iff` | PROVED |
| If no subordinate is stronger than `m`, any suppressing coalition has `E < |C|·m` | `suppressing_card_lower` | PROVED |
| Minimal winning size with equal strengths `e`, `kmin = ⌊E/e⌋₊ + 1`; winning predicate `E < k·e` | `kmin`, `Winning` | DEFINITION |
| Equal strengths (`E ≥ 0`, `e > 0`): `k` members win iff `k ≥ kmin` | `additive_winning_iff` | PROVED |
| The minimal coalition wins and loses if any one member leaves | `kmin_pivotal` | PROVED |
| Square law (`E, d, k ≥ 0`, `e > 0`): for `k` members of effectiveness `e` against a faction of `d` of effectiveness `E`, the winning inequality `E·d² < e·k²` holds iff `d·√(E/e) < k` (an inequality, not the ODE) | `square_winning_iff` | PROVED |
| A coalition (`k ≥ 1`) that wins additively against a lone dominant satisfies `E < e·k²` | `additive_imp_square` | PROVED |
| A dominant four times as strong as each subordinate: five needed additively, three under the square law | `four_times_stronger_example` | ILLUSTRATION |
| Under the square-law ODE, a coalition with `E·d² < e·k²` eliminates the dominant's faction in finite time | `coalition_eliminates_faction` | PROVED (from `square_law_winner`) |
| Parameters; member and outsider payoffs; stability (no member gains by leaving, no outsider by joining) | `Params`, `memberPayoff`, `outsiderPayoff`, `Stable` | DEFINITION |
| A stable winning coalition has exactly `kmin` members (`c > 0`): a larger one loses a member who can leave and still win | `stable_winning_eq_kmin` | PROVED |
| **A stable winning coalition exists iff `kmin ≤ n` and `c ≤ g`** | `stable_winning_iff` | PROVED |
| When `kmin ≥ 2` the empty coalition is also stable: the participation game has a second equilibrium in which nobody acts | `empty_coalition_stable` | PROVED |
| Coordination: the subordinates respond with a coalition iff a stable winning coalition exists. Assumes they can communicate, agree who joins, and rely on each other; the model does not derive this, and `empty_coalition_stable` shows it is needed | hypothesis `hcoord` of `egalitarian_iff` | NAMED PREMISE |
| The dominant's payoff from trying, given whether a coalition responds: `-P` if it does, `G` if not; refraining pays 0 | `dominatePayoff` | DEFINITION |
| **Egalitarian equilibrium**: under `hcoord`, with `G, P > 0`, trying to dominate pays less than refraining iff `kmin ≤ n` and `c ≤ g` | `egalitarian_iff` | CONDITIONAL (premise `hcoord`) |
| Boehm's historical claim that forager bands were egalitarian through such coalitions | — | THESIS (empirical; not addressed) |

## 3. Asabiya and the metaethnic frontier (`Asabiya.lean`)

P. Turchin (2003), *Historical Dynamics: Why States Rise and Fall*, Princeton University Press
(2018 edition doi 10.23943/princeton/9780691180779.001.0001). Stylised model **in the style of**
Turchin's argument, not his own equations [verify against Historical Dynamics].

| Claim | Declaration | Status |
|---|---|---|
| Frontier asabiya `S' = r·S·(1-S)`; interior `S' = -δ·S` | `frontierRate`, `interiorRate` | DEFINITION |
| Frontier fixed points (`r ≠ 0`): `S = 0` or `S = 1` | `frontier_fixed_iff` | PROVED |
| Frontier linearisation: slope `r` at 0, `-r` at 1 | `frontier_linearisation` | PROVED |
| Interior fixed point (`δ ≠ 0`): only `S = 0` | `interior_fixed_iff` | PROVED |
| Every interior solution is `S(t) = S(0)·e^{-δt}` | `interior_decay` | PROVED |
| One period in the interior multiplies asabiya by `q = e^{-δ}` | `interior_decay_one_period` | PROVED |
| Frontier solutions starting in `(0, 1)` converge to 1 | (not proved) | THESIS |
| Territory of `N` cells ranked by age; the newest `h` are frontier at `S_f`, a cell of rank `i ≥ h` has `S_f·q^(i-h)`; total and average; standing assumptions `0 ≤ S_f`, `0 ≤ q < 1` | `Params`, `cellAsabiya`, `total`, `avg`, `Valid` | DEFINITION |
| Cell asabiya is nonnegative, at most `S_f`, and does not rise with age | `cellAsabiya_nonneg`, `cellAsabiya_le_Sf`, `cellAsabiya_antitone` | PROVED |
| Average asabiya never rises as the territory grows from `N ≥ 1` | `avg_antitone` | PROVED |
| Total asabiya is at most `S_f·(h + 1/(1-q))` | `total_le` | PROVED |
| If `θ > 0` and `N > S_f·(h + 1/(1-q))/θ`, average asabiya is below `θ` | `avg_lt_of_large` | PROVED |
| If `N ≥ 1`, `h ≤ N` and `N·θ ≤ h·S_f`, average asabiya is at least `θ` | `avg_ge_of_small` | PROVED |
| Sizes below threshold are upward closed (`N ≥ 1`) | `avg_lt_of_le` | PROVED |
| Expansion rule: add a cell iff average asabiya `≥ θ`; territory size over time | `step`, `orbit` | DEFINITION |
| At each time the territory is either at a fixed point or has grown every period so far | `orbit_fixed_or_grows` | PROVED |
| Once at a fixed point, the territory stays there | `orbit_stays` | PROVED |
| Every size the territory has passed through had average asabiya at least `θ` | `passed_sizes_above` | PROVED |
| **Imperial expansion stops** (`θ > 0`): from any start, the territory is constant after finitely many periods, at a size where average asabiya is below `θ`, no larger than `max N₀ (⌊S_f·(h + 1/(1-q))/θ⌋₊ + 1)` | `expansion_stops` | PROVED |
| **Exact stopping size** (`θ > 0`, `N₀ ≥ 1`): the final size is the least size `≥ N₀` with average below `θ`; all sizes in `[N₀, N*)` are at or above `θ`, all sizes `≥ N*` below | `expansion_stops_exact` | PROVED |
| Rise-and-fall cycles (contraction, renewed frontier asabiya) | (not modelled) | THESIS |

## 4. War and altruism (`WarAltruism.lean`)

S. Bowles (2009), "Did warfare among ancestral hunter-gatherers affect the evolution of human
social behaviors?", *Science* 324(5932):1293–1298, doi 10.1126/science.1168112. The model follows
the logic of Bowles's argument by plugging war into the between-group competition model of
`docs/SOCIAL_STRUCTURE.md` section 3; it is not a transcription of his equations [verify the exact
form of his condition].

| Claim | Declaration | Status |
|---|---|---|
| Expected fitness with war frequency `κ`, win probability `1/2 + λ·(Z_g - z̄)`, and an additive shock of `+1` to each member's fitness for a win and `-1` for a loss | `warFitness` | DEFINITION |
| War is between-group competition of strength `β = 2κλ` | `warFitness_eq` | PROVED |
| With `w̄ > 0`: the altruistic trait's mean rises iff `c·Var(z) < 2κλ·Var_between` | `war_altruism_rises_iff` | PROVED (via `cooperation_rises_iff`) |
| Between-group share of variance `F_ST = Var_between / Var(z)` | `fst` | DEFINITION |
| With `w̄ > 0`, `Var(z) > 0`: rises iff `c < 2κλ·F_ST` | `war_altruism_rises_iff_fst` | PROVED |
| With `w̄ > 0` and `λ, F_ST, Var(z) > 0`: rises iff `κ > c / (2λ·F_ST)` (critical war frequency) | `critical_war_frequency` | PROVED |
| No war (`κ = 0`), `w̄ > 0`, `c > 0`, `Var(z) > 0`: the trait does not rise | `no_war_no_altruism` | PROVED |
| Ancestral war rates and `F_ST` values met the condition | — | THESIS (empirical; not addressed) |

All four results are one-generation Price-equation statements; nothing is iterated.

## Targets attempted and what did not go through

* All four targets have proved results.
* Lanchester: the square-law winner condition is proved as an iff (finite-time elimination,
  survivors, converse). The linear-law winner is CONDITIONAL on `y` staying nonnegative, which a
  uniqueness argument would give but is not proved here.
* Reverse dominance: the egalitarian equilibrium is CONDITIONAL on the coordination premise
  `hcoord`, and `empty_coalition_stable` shows why the premise cannot be dropped. The game uses
  equal, additive strengths; the square-law variant is proved for the winning condition, not for
  the game; unequal strengths get only the existence iff and a size lower bound.
* Asabiya: per-cell fixed points and interior decay are proved from the ODEs; convergence of
  frontier asabiya to 1 is not. The territory model takes frontier asabiya as a constant. No cycle
  is claimed.
* War and altruism: one-generation condition only.
