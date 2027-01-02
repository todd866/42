# Who gets the next turn, and how large does the committee become?

[Experiment](../tools/rota_evolution.py) · [Lean arguments below](#lean-checks) · [Earlier attendance model](https://github.com/todd866/42/blob/fb583ddde164c8ec1076746a9d65149809006ab1/docs/ROTA_SHOCK.md) · [Assemblies](ASSEMBLIES.md)

**Eleven was the most frequent size in the baseline, even when only random nominations were allowed.** Under fluctuating attendance the most frequent inherited size was twelve. This model gives a concrete way to separate the price of coordinating people from the price of recording who has spoken.

## Two levels of selection

Imagine four seats in a circle. Seats zero and two pass two places ahead. Seats one and three pass one place ahead. Starting at zero, the speakers are 0, 2, 0, 2. A rule held by half the members gets every turn. If one random seat copies the rule of a random turn, its expected share rises from 1/2 to 5/8. Yet the committee hears only two people. A clerk who prevents repeats makes all four audible, removes the imitation advantage and increases committee output from 2/74 to 4/82 under the baseline charges.

In general, a rule with seat share $s$ and turn share $t$ has expected share $s+(t-s)/n$ after one such replacement on a fixed roster. Committees in turn are copied in proportion to distinct voices heard per unit of expenditure. A participant's influence and a committee's output can pull in opposite directions.

### What can evolve

Start with 96 committees of four. All draw a random other speaker and none keeps a list. In each meeting a uniform starting seat begins a round of exactly as many turns as active seats. Each speaker applies their own current rule.

* Draw another seat uniformly.
* Repeat the incoming step. With no previous step, draw afresh.
* Pass a fixed number of places forward, wrapping the step into the range 1 through $n-1$.

A committee with a list redirects any duplicate nomination to a uniform unheard seat. Each daughter copies a parent chosen by its realized output. One random member copies the rule used by a random speaking turn. With probability 5% each, insert a member copying a random turn or remove a random member, retaining at least two. There is no upper size limit. With 10% probability one member redraws a rule uniformly from the two special rules and all current nonzero steps. The committee toggles its list with probability 2%. These choices supply the rule vocabulary and mutation process. They give no reward to a particular size or to primality.

## What happened

Each row uses seeds 0–11, 400 generations and the last 100 generations of observations. Size is the inherited roster. Mode pools committee observations. The median is across runs of each run's mean size. List use is the share of committee observations with a list. Coverage is distinct active seats divided by turns, pooled across meetings.

| Change from baseline | Mode | Median mean size | List use | Coverage |
|---|---:|---:|---:|---:|
| Baseline | 11 | 11.54 | 44.1% | 94.5% |
| Quarter price per pair | 21 | 21.92 | 81.2% | 96.7% |
| Four times price per pair | 5 | 5.73 | 56.2% | 96.5% |
| Free list | 11 | 11.45 | 92.6% | 98.0% |
| List fee of eight | 11 | 10.86 | 5.8% | 91.1% |
| Shared attendance shocks | 12 | 11.96 | 37.7% | 94.4% |
| Start with twenty | 11 | 11.77 | 81.9% | 96.4% |
| Zero price per pair | 36 | 33.81 | 53.1% | 89.1% |
| Copy uniform seats | 11 | 11.34 | 42.0% | 94.8% |
| Fresh draws only, list allowed | 11 | 11.53 | 90.9% | 97.1% |

With a free list, 7.1% of seats carried the explicit one-step rule. At a fee of eight that fraction reached 53.1%. These are stored rules, excluding larger steps that happen to wrap to one. Starting with twenty changed the prevalence of lists considerably despite a similar mean size. The experiment does not establish equilibrium.

In the shock treatment every committee gains or loses a seat with equal probability, sharing the sign for a generation. A guest copies a random member's rule. Departures and insertion positions are uniform. Membership returns to the inherited roster before imitation. A temporary seat counts as a distinct voice. The uniform imitation control samples donors from the roster. The fresh-draw control disables personal rule mutations.

## Where size comes from

Charge setup $a=64$, one unit per turn, $c=1$ per unordered active pair and an extra $f=2$ per active seat when a list is used. These are illustrative prices. For a fixed list policy let $l$ be the total linear charge per seat. With full participation the return is

$$G(n)=\frac{n}{a+ln+c n(n-1)/2}.$$

An integer $m$ maximises this return over all positive integer sizes when

$$c m(m-1)\le 2a\le c m(m+1).$$

The linear charge cancels in the comparison. For the three positive pair prices 0.25, 1 and 4 the ideal sizes are 23, 11 and 6. With no pair cost the ideal return increases at every size. Finite runs still have finite sizes. This is a consequence of the assumed cost structure. Eleven cannot be taken as independent evidence for a prime effect.

If an unassisted meeting hears $u$ distinct people at base cost $b$, the clerk pays off when $ufn < (n-u)b$. The full-participation optimum does not predict the entire mixed population, since coverage depends on rules and mutations. No empirical committee or historical claim follows from the assumed equal value of each voice.

## Lean checks

The block checks the fixed-roster imitation calculation, numerical conflict, cost comparison, global sufficient optimum condition, linear control, clerk threshold and expected share comparison. The simulation and its behavioural assumptions are separate. With Python 3.12.3 and a Lean 4.36 Mathlib environment, run the following from the public repository root. The check command uses the current Lake project.

~~~sh
python3 -B tools/rota_evolution.py
(cd lean && python3 -B ../tools/rota_evolution.py --check)
~~~

```lean
import Mathlib

namespace Committee
noncomputable section

def bill (a l c n : ℝ) := a + l*n + c*n*(n-1)/2

theorem positive (a l c n : ℝ) (ha : 0 < a) (hl : 0 ≤ l)
    (hc : 0 ≤ c) (hn : 1 ≤ n) : 0 < bill a l c n := by
  unfold bill
  have h := sub_nonneg.mpr hn
  have h' : 0 ≤ n := by linarith
  positivity

theorem compareSizes (a l c n m : ℝ)
    (hn : 0 < bill a l c n) (hm : 0 < bill a l c m) :
    n / bill a l c n ≤ m / bill a l c m ↔
      0 ≤ (m-n)*(2*a-c*m*n) := by
  rw [div_le_div_iff₀ hn hm]
  unfold bill
  constructor <;> intro h <;> linarith

/-- Discreteness: m and n differ by at least one unless identical. -/
theorem optimum (a l c m n : ℝ) (hc : 0 ≤ c) (hm : 0 < m)
    (dm : 0 < bill a l c m) (dn : 0 < bill a l c n)
    (disc : n ≤ m-1 ∨ n = m ∨ m+1 ≤ n)
    (left : c*m*(m-1) ≤ 2*a) (right : 2*a ≤ c*m*(m+1)) :
    n / bill a l c n ≤ m / bill a l c m := by
  rw [compareSizes _ _ _ _ _ dn dm]
  have h : 0 ≤ c*m := by positivity
  rcases disc with e|e|e
  · exact mul_nonneg (by linarith) (by linarith [mul_le_mul_of_nonneg_left e h])
  · simp [e]
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by linarith [mul_le_mul_of_nonneg_left e h])

theorem linear (a l n : ℝ) (ha : 0 < a) (hl : 0 ≤ l) (hn : 1 ≤ n) :
    n / bill a l 0 n < (n+1) / bill a l 0 (n+1) := by
  rw [div_lt_div_iff₀ (positive a l 0 n ha hl le_rfl hn)
    (positive a l 0 (n+1) ha hl le_rfl (by linarith))]
  unfold bill
  linarith

theorem clerk (b u n f : ℝ) (hb : 0 < b) (hd : 0 < b+f*n) :
    u/b < n/(b+f*n) ↔ u*f*n < (n-u)*b := by
  rw [div_lt_div_iff₀ hb hd]
  constructor <;> intro h <;> linarith

theorem share (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y by positivity)]
  · intro h
    linarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

/-- One uniform replacement with a donor sampled proportionally to turns.
    s is seat share, t is turn share. -/
def nextShare (s t n : ℝ) := s + ((1-s)*t - s*(1-t))/n

theorem imitation (s t n : ℝ) (hn : 0 < n) :
    s < nextShare s t n ↔ s < t := by
  unfold nextShare
  rw [lt_add_iff_pos_right,lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem tension :
    nextShare (1/2) 1 4 = 5/8 ∧ nextShare (1/2) (1/2) 4 = 1/2 ∧
    (2:ℝ)/bill 64 1 1 4 < 4/bill 64 3 1 4 := by
  norm_num [nextShare,bill]

end
#print axioms imitation
#print axioms tension
#print axioms positive
#print axioms compareSizes
#print axioms optimum
#print axioms linear
#print axioms clerk
#print axioms share
end Committee
```
