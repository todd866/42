# Knowledge, correlation and codes

Four Lean modules in `lean/Signalling/Games/` on what a shared signal or a public event does
for coordination that a chain of private ties cannot. Each declaration carries one label:
PROVED, PROVED-WEAKER, BRIDGE (a classical result re-proved), DEFINITION or THESIS (the
author's reading, not proved).

## 1. Correlated equilibrium (`CorrelatedEq.lean`)

Aumann, *Subjectivity and correlation in randomized strategies*, J. Math. Econ. 1 (1974).

| Declaration | Label | Statement |
|---|---|---|
| `isCE_convex` | PROVED | The correlated equilibria of a finite two-player game are a convex set, cut out by those inequalities. |
| `isCE_iff_halfspaces` | DEFINITION | `IsCE` unpacked: a distribution satisfying finitely many weak linear inequalities (one per player, recommendation and alternative). |
| `nash_isCE` | BRIDGE | Every mixed Nash equilibrium, as a product distribution, is a correlated equilibrium: the Nash set lies inside the convex set of correlated equilibria. |
| `chicken_nash_iff` | PROVED | Chicken (`(C,C)=(6,6)`, `(C,D)=(2,7)`, `(D,C)=(7,2)`, `(D,D)=(0,0)`): the Nash equilibria are exactly `(C,D)`, `(D,C)` and both yielding with probability `2/3`. |
| `nash_total_le` | PROVED | Every Nash total is at most `28/3`. |
| `traffic_light` | PROVED | The traffic light, `(C,D)` and `(D,C)` with probability `1/2` each, is a correlated equilibrium with total `9`. |
| `public_signal_total_le` | PROVED | A public signal whose every value leads to a Nash profile (the modelling assumption, stated as a hypothesis) gives a total of at most `28/3`. |
| `aumann_device` | BRIDGE | Uniform private recommendations on `(C,C),(C,D),(D,C)` form a correlated equilibrium with total `10 > 28/3`. |
| `ce_total_le`, `best_ce` | PROVED | The best total over all correlated equilibria is exactly `21/2`, at `(C,C)` w.p. `1/2`, `(C,D)`, `(D,C)` w.p. `1/4` each. |

A public signal does not beat Nash. A traffic light that both individuals see selects among
Nash equilibria, so its total is an average of Nash totals and never strictly exceeds the best
one (`traffic_light`: `9`; `public_signal_total_le`). The strict gain (`10`, and at best `21/2`, against `28/3`) needs the
signal to be partly private: each individual learns only its own recommendation.

Link to codes. The code-substitution model elsewhere in the repository compares the time cost
of reaching people through personal ties with reaching them through a learned role code, and
shows the code's reach is unbounded where ties' reach is bounded. A correlation device is the
game-theoretic form of the same object: one shared rule that assigns roles to people with no
tie between them, and whose roles are self-enforcing. THESIS (not proved): a shared code
functions as a correlation device.

## 2. The folk theorem (`FolkTheorem.lean`)

Friedman, *A non-cooperative equilibrium for supergames*, Rev. Econ. Stud. 38 (1971);
Fudenberg & Maskin, *The folk theorem in repeated games with discounting or with incomplete
information*, Econometrica 54 (1986).

Prisoner's dilemma with `S < P < R < T`; feasible payoffs from any distribution over profiles,
played via a public randomising device; deviation triggers permanent mutual defection.

| Declaration | Label | Statement |
|---|---|---|
| `folk` | PROVED-WEAKER | If both feasible payoffs exceed `P` by at least `m > 0`, the one-shot deviation conditions hold for every `δ ∈ [(T−S)/(T−S+m), 1)`. |
| `folk_exists` | PROVED-WEAKER | Every feasible payoff pair strictly above `P` satisfies the conditions for all `δ ∈ [δ₀, 1)`, where the statement names `δ₀ = (T−S)/(T−S+min(v₁−P, v₂−P)) < 1`. |
| `oneShot_ir` | PROVED | Conversely the conditions force each payoff `≥ P`. |
| `grim_threshold` | PROVED-WEAKER | For the cooperative path the one-shot conditions hold iff `δ ≥ (T−R)/(T−P)`. |
| `minmax_eq_P` | PROVED | In the prisoner's dilemma the best reply to any probability of cooperation earns at least `P`, and exactly `P` against defection: the minmax payoff equals the Nash payoff `P`. The link to the Fudenberg–Maskin theorem is not formalised. |

Why PROVED-WEAKER: only the one-shot deviation conditions of the stationary profile are
formalised, not the one-shot deviation principle that turns them into subgame perfection.
The full game-tree result for grim trigger, over all history-dependent strategies, is
`GrimTrigger.grim_isSPE_iff`. The general Fudenberg–Maskin theorem (minmax below Nash, more
than two players) is not formalised. The threshold `(T−S)/(T−S+m)` is sufficient, not sharp.

## 3. Agreeing to disagree (`AgreeToDisagree.lean`)

Aumann, *Agreeing to disagree*, Ann. Statist. 4 (1976).

| Declaration | Label | Statement |
|---|---|---|
| `tower` | PROVED | On a set that is a union of cells, the prior-weighted posterior sums to the prior mass of `A ∩ M`. |
| `agree` | BRIDGE | With a common prior (positive on every state) and finite partitions, if both posteriors of an event are common knowledge at some state, they are equal. |

Common knowledge is defined by Aumann's characterisation (a set containing the state, inside
the event, that is a union of cells of both partitions). Its equivalence with the infinite
"everyone knows that everyone knows" hierarchy is not formalised in this module.

## 4. The email game and public announcement (`EmailGame.lean`)

Rubinstein, *The electronic mail game: strategic behavior under "almost common knowledge"*,
Amer. Econ. Rev. 79 (1989); Halpern & Moses, *Knowledge and common knowledge in a distributed
environment*, J. ACM 37 (1990) [verify].

States `s ∈ ℕ` (`s = 0`: safe game; `s ≥ 1`: attack game with `s − 1` messages delivered),
prior `1−p` and `p ε (1−ε)^(s−1)`, `0 < p < 1/2`, `0 < ε < 1`, `0 < M < L`.

| Declaration | Label | Statement |
|---|---|---|
| `email_game` | BRIDGE | In every Bayesian Nash equilibrium (behaviour strategies) where individual 1 plays safe in the safe game, every type of both plays safe. |
| `allA_isBNE` | PROVED | Always playing safe is a Bayesian Nash equilibrium, so `email_game` is not vacuous. |
| `never_attack` | BRIDGE | Coordinated attack has probability `0` at every state, whatever the number of confirmations. |
| `depth_iff` | PROVED | "The game is the attack game" is mutual knowledge of depth `n` exactly at states `s ≥ n+1`. |
| `not_common_knowledge` | BRIDGE | It is never common knowledge. |
| `public_announcement_ck` | PROVED | In any model, a public announcement of `E` makes `E` known at every depth, at every state of `E`, in one step. |

Almost common knowledge (depth `s − 1`, as large as one likes) does not support coordinated
attack. The hypothesis that individual 1 plays safe in the safe game is Rubinstein's
(safe is weakly dominant for individual 1 in the safe game); it is assumed, not derived, here. A
public announcement gives full common knowledge at once.

Link to ritual. The ritual-reach model elsewhere in the repository shows that a shared ritual
code reaches strangers where personal ties cannot. `public_announcement_ck` and
`not_common_knowledge` give the epistemic side of that contrast: a public event produces
common knowledge in one step; private, unreliable messages never do after finitely many
deliveries. THESIS (not proved): a public ritual is such an announcement.

## Where this runs counter to the program's ontology

* **Fixed strategy programs and clocked rounds.** The folk theorem, grim trigger and the email
  game take strategies as fixed programs and play in discrete rounds with a stage game that
  repeats unchanged. People in a lasting relationship change what the game is; the repeated-game
  frame cannot represent that, and its equilibria describe stability of a rule, not how people
  come to hold one.
* **Low-dimensional records as the whole state.** A correlation device recommends one action
  from a small finite set, and the partition model of knowledge gives each person a cell of a
  finite state space. High-dimensional persons are being read through a few-valued record of
  the world. The results hold for that record.
* **Flat pairwise structure.** Everything here is for two players. Coordination among many
  persons through a shared code is the interesting case and is stated only as THESIS in the
  links to codes and ritual.
* **Common knowledge as an exact event.** The email game shows that the exact notion is
  fragile: depth `s - 1` of mutual knowledge, as large as one likes, still does not support
  coordinated attack. That is a literature-grade result about the formal notion, not about how
  people coordinate, who do so routinely on a shared public event.
* **What the source gets right.** A public event gives common knowledge in one step
  (`public_announcement_ck`), and private correlation can beat every Nash total. Both are
  kernel-checked here.

## Not done

* Full Fudenberg–Maskin folk theorem.
* Equivalence of the partition (meet) definition of common knowledge with the iterated
  hierarchy for general partition models.
