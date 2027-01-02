# Do committees still settle at eleven or twelve when they choose their contacts?

[Reproduction code](../tools/rota_network.py) · [Earlier speaking game](https://github.com/todd866/42/blob/a6f5ee24ac35dd43ff16f182fe62b3059b7991bf/docs/ROTA_EVOLUTION.md) · [Assemblies](ASSEMBLIES.md)

With stable attendance the most frequent roster size rose from 34 near generation 400 to 65 near generation 1,000. Restoring the earlier charge for every possible pair brought back eleven at generation 400. With attendance shocks that control gave ten. The particular result of twelve in the earlier game depends on more than the presence of fluctuations.

## What a participant controls

Each seat carries a set of permitted recipients, specified by forward offsets around a cyclic roster. A speaker picks uniformly among distinct permitted recipients. With a clerk the speaker excludes anyone already heard. If nobody is eligible, the meeting ends early. The committee still pays for the reserved slots. Any directed contact set excluding oneself can be represented at a given size.

Copying a contact rule copies relative offsets. A roster change wraps offsets into 1 through $n-1$, merging duplicate destinations for that meeting. The cyclic order, free resizing of contacts and the availability of a clerk are supplied. This experiment lets the social network change within that structure. It does not derive the order of seats or the underlying need for expertise.

## Who competes

* Each of 96 committees starts with four seats, all contacts open and no clerk. The first speaker is uniform. At most $n$ turns are available. Hearing a distinct active seat earns one unit. If $u$ seats speak, the committee's reproductive weight is $u/(64+n+2nb)$, where $b$ marks a clerk. No term counts links or possible pairs.
* Draw 96 daughter committees proportionally with replacement. In each copy a uniform seat imitates a random speaking turn. This favours voices with repeated turns. With 5% probability each, insert an imitator or remove a random seat, retaining at least two. There is no upper size bound.
* With probability 10% a random seat attempts a contact edit. Add a uniform possible offset or remove a uniform stored offset with equal probabilities, always adding when empty. Additions can duplicate an existing offset. With probability 2% the inherited clerk setting flips.
* Under shocks all committees temporarily gain or lose one seat with equal probabilities each generation. A guest copies a random resident, departures are uniform, and the inherited roster returns before imitation. Active size stays at least two.

## Results

| Treatment | Generation | Mode | Median mean size | Degree | Clerk use | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| Stable | 400 | 34 | 36.29 | 2.61 | 4.0% | 71.8% |
| Stable | 1,000 | 65 | 63.81 | 2.54 | 3.2% | 69.8% |
| Shocks | 400 | 35 | 35.92 | 2.59 | 4.4% | 71.3% |
| Shocks | 1,000 | 57 | 61.28 | 2.17 | 3.3% | 73.5% |
| Start at twenty | 400 | 45 | 44.25 | 18.59 | 9.5% | 68.0% |
| Uniform imitation | 400 | 35 | 34.89 | 2.51 | 4.2% | 72.6% |
| Free clerk | 400 | 37 | 34.77 | 2.93 | 46.6% | 70.6% |
| Complete contacts | 400 | 37 | 37.54 | 36.79 | 16.6% | 70.4% |
| Neutral committees | 400 | 3 | 5.34 | 0.82 | 47.0% | 41.4% |
| Restore pair charge | 400 | 11 | 11.05 | 2.76 | 45.8% | 87.4% |
| Restore charge with shocks | 400 | 10 | 10.16 | 2.94 | 55.8% | 88.0% |

Starting with twenty means nineteen initial contacts per member instead of three. At generation 400 the degree still reflects that difference. There is no evidence here for a universal optimal number of contacts. Even compulsory complete contacts produced large committees when contacts were free. The clearest effect comes from removing the pair charge. Larger committees sometimes hear a smaller fraction of their members even as the total number heard rises.

Each row pools the final 100 generations up to its horizon, using seeds 0–11. Mode counts inherited committee sizes. Median is over the 12 run means. Degree counts distinct outgoing contacts per inherited seat. Coverage is voices heard over all active seats. The two horizons reuse the same evolving populations. These are finite stochastic results, not equilibrium estimates.

The pair control adds $n(n-1)/2$ to the bill regardless of actual contacts. Neutral committees have equal reproductive weights while turn imitation continues. Uniform imitation draws donors from the inherited roster. The complete control restores all nominal contacts at every birth. As in all treatments, the clerk can still evolve.

## Why the size limit disappears in the ideal comparison

Give each member one outgoing contact to the next seat. From any starting point a single circuit reaches every seat exactly once, including after a one-seat change with offsets reinterpreted. This construction is feasible even though the population starts fully connected. We do not claim it is the network the simulations discover.

For a positive setup cost $a$, a committee with $u$ speakers out of $n$ and nonnegative additional administration $f$ has

$$\frac{u}{a+n+f} \le \frac{n}{a+n} < \frac{m}{a+m} \quad(m>n).$$

So a larger fully participating ring without a clerk can beat any particular smaller roster. For the shared shock comparison take nominal sizes of at least three so neither hits the lower boundary. This is an existence claim. It does not say a larger committee always performs better, that mutations must find the ring or that typical size grows indefinitely. An additional constraint such as a deadline, message failures, or a cost of reorganising could change the conclusion.

## Lean checks

The embedded proofs cover cyclic coverage, no self-contact, the resource comparisons, conditional imitation and relative growth in a two-type pool before mutation. The Python simulation is separate. The reported runs used Python 3.12.3 and the checks used Lean 4.36 with Mathlib. From the public root with dependencies built, run

~~~sh
python3 -B tools/rota_network.py
python3 -B tools/rota_network.py --controls
(cd lean && python3 -B ../tools/rota_network.py --check)
~~~

```lean
import Mathlib

namespace RotaNetwork

/-- One outgoing contact per member, the cyclic successor. -/
def seat {n : ℕ} (start t : ZMod n) := start + t

theorem everySeat {n : ℕ} (start : ZMod n) :
    Function.Bijective (seat start) := by
  constructor
  · intro a b h
    exact add_left_cancel h
  · intro y
    exact ⟨y-start, by simp [seat]⟩

theorem follows {n : ℕ} (start t : ZMod n) :
    seat start (t+1) = seat start t + 1 := by simp [seat,add_assoc]

theorem noSelf {n : ℕ} (h : 2 ≤ n) (x : ZMod n) : x + 1 ≠ x := by
  have : Fact (1 < n) := ⟨h⟩
  exact fun he => one_ne_zero (add_left_cancel (he.trans (add_zero x).symm))

/-- For a realised meeting, even the best coverage and free administration
    cannot match a larger fully participating ring, without shocks. -/
theorem beaten (a n m u f : ℝ) (ha : 0 < a) (hn : 0 < n)
    (hm : n < m) (hu : u ≤ n) (hf : 0 ≤ f) :
    u/(a+n+f) < m/(a+m) := by
  have mp : 0 < m := hn.trans hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ a+m by positivity),
    mul_lt_mul_of_pos_right hm ha, mul_nonneg mp.le hf]

theorem weather (a n m u v f g : ℝ)
    (ha : 0 < a) (hn : 1 < n) (hm : n < m)
    (hu : u ≤ n-1) (hv : v ≤ n+1) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    u/(a+(n-1)+f) < (m-1)/(a+(m-1)) ∧
    v/(a+(n+1)+g) < (m+1)/(a+(m+1)) :=
  ⟨beaten _ _ _ _ _ ha (by linarith) (by linarith) hu hf,
   beaten _ _ _ _ _ ha (by linarith) (by linarith) hv hg⟩

/-- Expected replacement of one seat, conditional on who had the floor. -/
theorem localCopy (s t n : ℝ) (hn : 0 < n) :
    s < s + ((1-s)*t - s*(1-t))/n ↔ s < t := by
  rw [lt_add_iff_pos_right,lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- A fitter group's share grows in a two-type pool before mutation. -/
theorem pool (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y by positivity)]
  · intro h
    linarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

#print axioms everySeat
#print axioms follows
#print axioms noSelf
#print axioms beaten
#print axioms weather
#print axioms localCopy
#print axioms pool
end RotaNetwork
```
