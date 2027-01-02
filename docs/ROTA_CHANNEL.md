# Do communication failures bring back eleven and twelve?

[Experiment](../tools/rota_channel.py) · [Earlier network model](https://github.com/todd866/42/blob/9c6ea4716130ce9e2dc1becda6b2f6e0084fa0ff/docs/ROTA_NETWORK.md) · [Lean checks below](#lean-checks)

**No consistent return to eleven and twelve.** The baseline produced modes of 21 and 15 near generation 400, then 28 and 24 near generation 1,000. One tighter setting produced eleven early. It did not last. The model does give a reason for finite preferred sizes without billing every potential pair.

## What a failed handoff costs

Start with the same 96 four-member teams and all contacts open. A speaker randomly nominates an eligible contact. Each participant can inherit, add or remove relative contact offsets around the roster. A clerk excludes past speakers. No eligible contact ends the meeting. Each active seat reserves one turn and the first speaker is uniform.

* Each attempted handoff incurs a delay of zero, one or two ticks with equal probability.
* Each of the other eligible contacts independently picks one of eight reply slots. If anyone matches the nominee's slot the handoff fails. For degree $d$ the probability of no collision is $(7/8)^{d-1}$.
* After a clear reply the receiver's cumulative timing error changes by plus or minus one tick with equal probabilities. It starts at zero. Crossing outside the allowed interval from −3 to 3 loses synchrony.
* Either failure adds one timeout tick and ends the baseline meeting. The retry treatment permits one more attempt at the same handoff, resetting the accumulated error after loss of synchrony. Delay and timing noise are independent modelling choices.

The committee earns $u/(64+n+2nb+D)$, where $u$ counts distinct speakers, $n$ counts active seats, $b$ indicates a clerk and $D$ counts delays and timeouts actually incurred. Failed attempts also forfeit later voices. No pair tariff or upper size limit is present. Setup, reserved turns and clerk charges remain. Communication parameters are illustrative, not estimated from meetings.

Committees reproduce proportionally to realized scores. In a daughter, a random member copies the contact pattern of a random speaking turn. Adding a member who copies a turn or removing a random member each has probability 5%, with a minimum of two. A random seat attempts a contact edit with probability 10% and the clerk flag flips with probability 2%. On resizing, destinations wrap through the available nonzero steps. Shocks temporarily add a guest copying a resident or remove a random resident with equal probabilities, sharing the sign across teams. Inherited size is restored before ordinary edits.

## Results

| Channel | Horizon | Pooled modal size | Median run mean | Share heard |
|---|---:|---:|---:|---:|
| Baseline | 400 | 21 | 20.71 | 56.2% |
| Attendance shocks | 400 | 15 | 17.30 | 56.9% |
| Baseline | 1,000 | 28 | 24.62 | 49.3% |
| Attendance shocks | 1,000 | 24 | 23.05 | 50.5% |
| Tolerance two | 400 | 11 | 14.60 | 47.6% |
| Tolerance two | 1,000 | 17 | 16.62 | 43.1% |
| Tolerance two with shocks | 1,000 | 18 | 17.71 | 41.1% |
| Tolerance four | 400 | 23 | 22.57 | 65.6% |
| Tolerance six | 400 | 17 | 19.76 | 79.7% |
| One retry | 400 | 28 | 26.95 | 89.0% |
| Delay only | 400 | 33 | 32.18 | 73.2% |
| Collisions only | 400 | 21 | 26.77 | 88.0% |
| Timing error only | 400 | 26 | 25.76 | 45.5% |
| Four reply slots | 400 | 17 | 16.44 | 59.5% |
| Sixteen reply slots | 400 | 17 | 17.54 | 59.2% |
| Double delays | 400 | 14 | 17.04 | 60.5% |

Each treatment uses seeds 0–11, pooling the last 100 generations up to each horizon. Modes concern inherited seats. The median is taken over twelve run means. Coverage divides total distinct speakers by total active seats. Horizons reuse trajectories. The tighter tolerance follow-up was chosen after the early result. Only three of twelve individual runs had mode eleven in that early window. No convergence is asserted.

At generation 400 baseline meetings paid 11.67 extra ticks on average. One retry raised this to 27.95, while coverage rose from 56.2% to 89.0%. The baseline lost synchrony on about 5.7% of attempts and experienced collisions on 0.3%. Isolated treatments change who survives across generations, so their effects need not add up.

## A finite size bound from timing

For a fixed roster and no retries, ignore early stops and let $h$ be the first excluded absolute timing error. From error $z$ the quantity $h^2-z^2$ falls by one in expectation per unbiased step. Count the first speaker as one turn. A failed step earns no new turn. Lean bounds the resulting finite-horizon expected turn count by $h^2$ starting from zero. Stopping earlier can only reduce turns. This bound is on the mean, not on every meeting.

At baseline $h=4$. Since distinct voices cannot exceed turns and delays are nonnegative, expected score is at most $16/(64+n)$. This upper bound tends to zero, unlike the earlier reliable ring. With even one positive-scoring candidate only finitely many sizes can beat it in expected raw score.

For a fixed ring passing to the next seat without a clerk, every successful handoff adds a new voice and collisions are impossible. The exact Python calculation counts surviving timing walks, first exits and delay sums. A first exit on attempt $j$ leaves $j$ voices, charges $j$ delays and one timeout. A surviving walk earns all $n$ voices. The code averages the score over these outcomes using rational arithmetic. **Size 24 uniquely maximizes expected score in this family**, about 0.128680. It checks sizes 2–61, by which point the decreasing upper bound is below the best score. This does not identify the optimal network over all contact patterns or the long-run winner under mutation.

## Lean checks

The proofs cover the potential identity, turn recursion with independent unbiased steps and a continuation factor in the unit interval, baseline bound, per-path cost inequality, cutoff comparison, imitation and two-type share comparison. The interpretation as a meeting, expectation over realized costs, exact ring enumeration and evolving population experiments are outside Lean.

Run from the public repository root with Python 3.12.3 and Lean 4.36 with Mathlib available. The last command uses the current Lake project.

~~~sh
python3 -B tools/rota_channel.py
python3 -B tools/rota_channel.py --controls
python3 -B tools/rota_channel.py --followup
(cd lean && python3 -B ../tools/rota_channel.py --check)
~~~

```lean
import Mathlib

noncomputable section
namespace RotaChannel

/-- Expected turns with a horizon m, including the current valid turn.
    The exit boundary h is one past the allowed error. The factor c can
    stop a relay before its next unbiased timing step. -/
def turns (h : ℤ) (c : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | m+1, z => if -h < z ∧ z < h then
      1 + c m z * ((turns h c m (z-1) + turns h c m (z+1))/2)
    else 0

def potential (h z : ℤ) : ℝ := (h:ℝ)^2 - (z:ℝ)^2

theorem potentialStep (h z : ℤ) :
    1 + (potential h (z-1) + potential h (z+1))/2 = potential h z := by
  unfold potential
  push_cast
  ring

theorem turnBound (h : ℤ) (c : ℕ → ℤ → ℝ)
    (hc : ∀ m z, 0 ≤ c m z ∧ c m z ≤ 1)
    (m : ℕ) (z : ℤ) (lo : -h ≤ z) (hi : z ≤ h) :
    0 ≤ turns h c m z ∧ turns h c m z ≤ potential h z := by
  have nonneg (w : ℤ) (l : -h ≤ w) (u : w ≤ h) : 0 ≤ potential h w := by
    unfold potential
    have a : 0 ≤ (h:ℝ) + w := by exact_mod_cast (show 0 ≤ h+w by omega)
    have b : (w:ℝ) ≤ h := by exact_mod_cast u
    nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
  induction m generalizing z with
  | zero => exact ⟨le_rfl, nonneg z lo hi⟩
  | succ m ih =>
    rw [turns]
    split
    · obtain ⟨al,au⟩ := ih (z-1) (by omega) (by omega)
      obtain ⟨bl,bu⟩ := ih (z+1) (by omega) (by omega)
      obtain ⟨cl,cu⟩ := hc m z
      have ab : 0 ≤ (turns h c m (z-1) + turns h c m (z+1))/2 := by positivity
      refine ⟨by positivity, ?_⟩
      linarith [potentialStep h z, mul_le_mul_of_nonneg_right cu ab]
    · exact ⟨le_rfl,nonneg z lo hi⟩

theorem baseline (m : ℕ) (c : ℕ → ℤ → ℝ)
    (hc : ∀ i z, 0 ≤ c i z ∧ c i z ≤ 1) :
    turns 4 c m 0 ≤ 16 := by
  have e := (turnBound 4 c hc m 0 (by decide) (by decide)).2
  norm_num [potential] at e
  exact e

theorem pathCost (u n extra : ℝ) (hu : 0 ≤ u) (hn : 0 < n) (he : 0 ≤ extra) :
    u/(64+n+extra) ≤ u/(64+n) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg hu he]

/-- Once a candidate achieves value v, every such larger size loses. -/
theorem cutoff (n v h : ℝ) (hn : 0 < n) (hv : 0 < v)
    (big : h^2/v < 64+n) : h^2/(64+n) < v := by
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hv] at big
  linarith

theorem imitate (s t n : ℝ) (hn : 0 < n) :
    s < s + ((1-s)*t-s*(1-t))/n ↔ s < t := by
  rw [lt_add_iff_pos_right,lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem selectShare (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y by positivity)]
  · intro h
    linarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

#print axioms potentialStep
#print axioms turnBound
#print axioms baseline
#print axioms pathCost
#print axioms cutoff
#print axioms imitate
#print axioms selectShare
end RotaChannel
```
