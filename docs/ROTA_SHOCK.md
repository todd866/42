# When does a committee of twelve outperform thirteen?

A chair wants a proposal to reach every member in one round. The clerk sees who passes it to whom. Can the clerk tell from a ledger of handoffs whether anyone was left out? Can a change in attendance make twelve a better nominal size than thirteen?

This companion to [Assemblies](ASSEMBLIES.md) adapts the [Workshop fluctuation model](https://github.com/todd866/workshop/blob/e2eafbd0da52cf83baa9c2f44085d4357f540c94/checks/cut-readout/SHELL_SHOCK.md). It replaces resource harvest with one unit of value for hearing every active member. All results concern stipulated procedures. They supply no historical account of superstition.

## Identical handoff statistics, different access

Assign fixed seats around a circle. The first speaker is uniform. There are exactly as many turns as active members. Repeat speakers use up turns. Compare three rules.

| Rule | Chance everyone speaks with six members |
|---|---:|
| Pick one nonzero step uniformly and repeat it around the circle | 40% |
| Pick a fresh uniform speaker other than the current one each turn | 3.84% |
| Shuffle the list once and follow it without replacement | 100% |

At **each** handoff position, each ordered pair of different members has probability $1/[n(n-1)]$ under all three rules. For the fixed step, each pair determines exactly one step and one starting seat at that position. For fresh draws uniformity passes to the next speaker. For the shuffle, symmetry gives the same probability. These are ensemble marginals. A clerk who retains the order of successive handoffs can distinguish the rules.

Under fresh draws the success probability is $(n-1)!/(n-1)^{n-1}$. Under the repeated step it is $C(n)=\varphi(n)/(n-1)$ because the step must be coprime to the size. A member who sees the first two speakers and knows the seating can predict every later speaker under the repeated step. Under fresh draws their best next-speaker success rate is $1/(n-1)$. The same pair ledger can therefore hide both exclusion and predictability.

For example, with 17 active members every repeated nonzero step covers the group and the first handoff fixes the entire sequence. Nothing in this model forces a loss of predictability above 13. Testing that claim in a social setting would require specifying what participants can see and how the rule changes with size.

## A decision for the chair

With probability $q$ the nominal roster gains or loses one person, equally likely, before the draw. Members reseat in cyclic order. The next meeting starts from the nominal roster. For the repeated step the chair's expected value is

$$V_n=(1-q)C(n)+q[C(n-1)+C(n+1)]/2.$$

Twelve moves to 11 or 13, both with complete coverage. Thirteen moves to 12 or 14, with coverage 4/11 and 6/13. Hence

$$V_{12}-V_{13}=(175q-91)/143.$$

**Twelve wins above 52%, thirteen below, and they tie at 52%.** The Workshop threshold of about 61.87% prices productive yield differently. Here the chair can instead pay for a clerk to maintain a shuffled list. With a fee $c$ in units of a completed consultation, the list is strictly worthwhile exactly when $c<1-V_n$. At $q=1$ that leaves no positive fee worth paying at twelve and permits a fee below $84/143$ at thirteen. This assumes everyone follows the chosen procedure. Strategic refusal and unequal value of voices remain open.

Among nominal sizes 4 through 100, the sizes that guarantee coverage under a certain one-person shock are 4, 6, 12, 18, 30, 42, 60 and 72. These lie between twin primes. The guarantee depends on one-person changes and a fixed step. With the shuffle every size guarantees coverage.

## Checks

From the public repository root with Lean 4.36.0 on PATH, run `python3 -B tools/rota_shock.py`. The script checks every ordered handoff marginal by enumeration for sizes 3–6, checks orbit coverage through 101 and checks the comparison at 101 rational shock rates. It also runs the Lean block below. Lean checks the four orbit counts and the scaled integer comparison for rational $q=a/b$ with positive denominator. The probability derivation and interpretation are written arguments.

```lean
import Std
namespace RotaShock

def covered (n : Nat) : Nat :=
  ((List.range n).filter fun d =>
    d != 0 && ((List.range n).map fun i => i*d % n).eraseDups.length == n).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem counts : covered 11 = 10 ∧ covered 12 = 4 ∧
    covered 13 = 12 ∧ covered 14 = 6 := by decide

-- Rates multiplied by 286*b, where the shock probability is a/b.
def twelve (a b : Nat) := 104*(b-a) + 286*a
def thirteen (a b : Nat) := 286*(b-a) + 118*a

theorem switchPoint (a b : Nat) (h : a ≤ b) :
    thirteen a b < twelve a b ↔ 13*b < 25*a := by
  unfold thirteen twelve
  omega

#print axioms counts
#print axioms switchPoint
end RotaShock
```
