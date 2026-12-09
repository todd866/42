/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

set_option linter.unusedSectionVars false

/-!
# Reputation in the finite chain store (Kreps–Wilson; Milgrom–Roberts)

The chain store of `ChainStore`, with incomplete information: with prior probability `μ` the
incumbent is a *tough* type that always fights. The normal incumbent gets `a > 1` when an
entrant stays out, `0` if it accommodates and `−1` if it fights; an entrant gets `0` out, `b` if
accommodated and `b − 1` if fought, with `0 < b < 1`. `p` is the entrants' current belief that
the incumbent is tough; `k` the number of rounds left, counting the current one.

The key lemmas of the sequential equilibrium:

* `posterior_acc`: after an accommodation the belief drops to `0` (a tough type never
  accommodates), and the rest is the complete-information chain store.
* `posterior_fight`, `posterior_hits`: after a fight the belief rises by Bayes' rule; if the
  normal type fights with probability `β(p, q) = p(1 − q)/((1 − p) q)`, the posterior is exactly
  `q`.
* `beta_lt_one_iff`: the normal type mixes (`β < 1`) iff `p < q`. In the equilibrium
  `q = b^(k−1)`, so with reputation `p ≥ b^(k−1)` the normal type fights for certain: early
  entrants are fought, keeping the reputation intact.
* `deterred_iff`: given that behaviour, the entrant stays out iff `p ≥ b^k`.
* `entry_rounds`: before any entry the belief stays at the prior `μ`, so entry can occur only in
  the final `K(μ, b) = ⌈log μ / log b⌉ − 1` rounds, however long the chain; in every earlier
  round the entrant stays out.
* `mimic_pays` (CONDITIONAL): fighting an early entrant is worth it to the normal type when the
  next round is then deterred, because `a > 1`.

Not formalised: the full sequential-equilibrium construction (the entrants' mixing in the
final rounds and the normal type's indifference there).

## References
* D. M. Kreps & R. Wilson, *Reputation and imperfect information*, J. Econ. Theory 27 (1982),
  253–279.
* P. Milgrom & J. Roberts, *Predation, reputation, and entry deterrence*, J. Econ. Theory 27
  (1982), 280–312.
-/

namespace Unification.Signalling.GameTheory.KrepsWilson

/-- DEFINITION. Probability of a fight after entry: tough fights, normal fights with prob `β`. -/
def fightProb (p β : ℝ) : ℝ := p + (1 - p) * β

/-- DEFINITION. Belief in toughness after a fight (Bayes' rule). -/
noncomputable def postFight (p β : ℝ) : ℝ := p / fightProb p β

/-- DEFINITION. Belief in toughness after an accommodation (a tough type never accommodates). -/
noncomputable def postAcc (p β : ℝ) : ℝ := p * 0 / (p * 0 + (1 - p) * (1 - β))

/-- DEFINITION. Entrant's expected payoff from entering, given the fight probability. -/
def entryPay (b f : ℝ) : ℝ := (1 - f) * b + f * (b - 1)

/-- PROVED. Entering pays `b − f`: the entrant enters iff the fight probability is below `b`. -/
theorem entryPay_eq (b f : ℝ) : entryPay b f = b - f := by unfold entryPay; ring

/-- BRIDGE. After an accommodation the belief is `0`. -/
theorem posterior_acc (p β : ℝ) : postAcc p β = 0 := by simp [postAcc]

/-- DEFINITION. The normal type's fighting probability that makes the posterior equal `q`. -/
noncomputable def beta (p q : ℝ) : ℝ := p * (1 - q) / ((1 - p) * q)

/-- PROVED. With that mixing, a fight happens with probability `p / q`. -/
theorem fightProb_beta {p q : ℝ} (hp1 : p < 1) (hq : 0 < q) : fightProb p (beta p q) = p / q := by
  unfold fightProb beta
  have : (1 - p) ≠ 0 := by linarith
  field_simp
  ring

/-- BRIDGE. And the posterior after a fight is exactly `q`. -/
theorem posterior_hits {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    postFight p (beta p q) = q := by
  unfold postFight
  rw [fightProb_beta hp1 hq]
  field_simp

/-- PROVED. The normal type mixes (`β < 1`) iff `p < q`; at `p ≥ q` it must fight for certain. -/
theorem beta_lt_one_iff {p q : ℝ} (hp1 : p < 1) (hq : 0 < q) :
    beta p q < 1 ↔ p < q := by
  unfold beta
  have hd : 0 < (1 - p) * q := by have : 0 < 1 - p := by linarith
                                  positivity
  rw [div_lt_one hd]
  constructor <;> intro h <;> nlinarith

/-- DEFINITION. Equilibrium fight probability with `k ≥ 1` rounds left and belief `p`: the
normal type fights for certain if `p ≥ b^(k−1)`, otherwise mixes so the posterior is
`b^(k−1)`. -/
noncomputable def kwFight (b : ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  if b ^ (k - 1) ≤ p then 1 else p / b ^ (k - 1)

/-- BRIDGE. Given that behaviour, the entrant stays out (entering does not pay) iff `p ≥ b^k`. -/
theorem deterred_iff {b p : ℝ} (hb : 0 < b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    entryPay b (kwFight b k p) ≤ 0 ↔ b ^ k ≤ p := by
  rw [entryPay_eq]
  have hpow : b ^ k = b * b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < b ^ (k - 1) := pow_pos hb _
  unfold kwFight
  split_ifs with h
  · constructor
    · intro _
      calc b ^ k = b * b ^ (k - 1) := hpow
        _ ≤ 1 * b ^ (k - 1) := by gcongr
        _ ≤ p := by linarith
    · intro _; linarith
  · rw [sub_nonpos, le_div_iff₀ hpos, ← hpow]

/-- DEFINITION. The number of final rounds in which entry can occur. -/
noncomputable def K (μ b : ℝ) : ℕ := ⌈Real.log μ / Real.log b⌉₊ - 1

/-- BRIDGE (Kreps–Wilson). Before any entry the belief is the prior `μ`. With `k ≥ 1` rounds
left, the entrant is deterred iff `k > K(μ, b)`: entry can occur only in the final `K` rounds,
`K = ⌈log μ / log b⌉ − 1`, whatever the length of the chain. -/
theorem entry_rounds {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    entryPay b (kwFight b k μ) ≤ 0 ↔ K μ b < k := by
  rw [deterred_iff hb hb1 hk]
  have hlb : Real.log b < 0 := Real.log_neg hb hb1
  have hpk : 0 < b ^ k := pow_pos hb k
  have h1 : b ^ k ≤ μ ↔ Real.log μ / Real.log b ≤ k := by
    rw [← Real.log_le_log_iff hpk hμ, Real.log_pow, div_le_iff_of_neg hlb]
  rw [h1]
  unfold K
  constructor
  · intro h
    have : ⌈Real.log μ / Real.log b⌉₊ ≤ k := Nat.ceil_le.mpr h
    omega
  · intro h
    have : ⌈Real.log μ / Real.log b⌉₊ ≤ k := by omega
    exact Nat.ceil_le.mp this

/-- CONDITIONAL. Fighting an early entrant pays the normal type: if after the fight the next
round is deterred (worth `a`, plus a continuation `c ≥ 0`), while after accommodating the belief
is `0` and the continuation is the complete-information chain store, worth `0` here
(`ChainStore.chain_store` with accommodation payoff `0`), then `−1 + a + c > 0` whenever
`a > 1`. -/
theorem mimic_pays {a c : ℝ} (ha : 1 < a) (hc : 0 ≤ c) : 0 < -1 + (a + c) := by linarith

end Unification.Signalling.GameTheory.KrepsWilson

#print axioms Unification.Signalling.GameTheory.KrepsWilson.posterior_hits
#print axioms Unification.Signalling.GameTheory.KrepsWilson.beta_lt_one_iff
#print axioms Unification.Signalling.GameTheory.KrepsWilson.deterred_iff
#print axioms Unification.Signalling.GameTheory.KrepsWilson.entry_rounds
