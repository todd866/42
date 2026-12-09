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
* `postFight_ge`, `posterior_hits`: after a fight the belief does not fall; if the normal type
  fights with probability `β(p, q) = p(1 − q)/((1 − p) q)`, the posterior is exactly `q`.
* `beta_lt_one_iff`: the normal type mixes (`β < 1`) iff `p < q`. In the equilibrium
  `q = b^(k−1)`, so with reputation `p ≥ b^(k−1)` the normal type fights for certain: early
  entrants are fought, keeping the reputation intact.
* `deterred_iff`: against that incumbent behaviour, the entrant's best reply is to stay out iff
  `p ≥ b^k`.
* `entry_rounds`: before any entry the belief stays at the prior `μ`, so entry can occur only in
  the final `K(μ, b) = ⌈log μ / log b⌉ − 1` rounds, however long the chain; in every earlier
  round the entrant stays out. `fights_early`: in rounds with at least `K + 2` left, an entrant
  would be fought for certain.
* `fight_keeps_deterrence`, `accommodate_invites`, `mimic_pays`: the normal type's incentive to
  mimic. Fighting with reputation `p ≥ b^(k−1)` (fighting for certain) leaves the belief at `p`,
  which deters the next entrant (worth `a`); accommodating sets the belief to `0`, after which
  every later entrant's entry pays `b > 0`. So fighting at cost `1` pays when `a > 1`.

The equilibrium itself (optimality of the incumbent's rule against arbitrary deviations, the
entrants' mixing at the threshold, the belief rule) is constructed in `KrepsWilsonEq`, where
`KrepsWilsonEq.fightProb_βs` shows that `kwFight` is the fight probability the equilibrium
implies. `K` counts the rounds in which entering is strictly profitable; the rounds in which entry
has positive probability are counted in `KrepsWilsonEq.entry_prob_pos_iff`.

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

/-- PROVED. After a fight the belief does not fall. -/
theorem postFight_ge {p β : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    p ≤ postFight p β := by
  unfold postFight fightProb
  have hf : 0 < p + (1 - p) * β := by nlinarith
  have hf1 : p + (1 - p) * β ≤ 1 := by nlinarith
  rw [le_div_iff₀ hf]
  nlinarith

/-- PROVED. If the normal type fights for certain, a fight leaves the belief unchanged. -/
theorem postFight_one (p : ℝ) : postFight p 1 = p := by
  unfold postFight fightProb; simp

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

/-- BRIDGE (Kreps–Wilson). Against the fight probability `kwFight`, which is the one the
equilibrium of `KrepsWilsonEq` implies (`KrepsWilsonEq.fightProb_βs`), entering does not pay iff
`p ≥ b^k`. -/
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

/-- BRIDGE (Kreps–Wilson; the equilibrium is `KrepsWilsonEq`). Before any entry the belief
is the prior `μ`. With `k ≥ 1` rounds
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

/-- PROVED. In rounds with at least `K + 2` left, an entrant would be fought for certain. -/
theorem fights_early {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hb1 : b < 1) {k : ℕ}
    (hk : K μ b + 2 ≤ k) : kwFight b k μ = 1 := by
  have h := (entry_rounds hμ hb hb1 (k := k - 1) (by omega)).mpr (by omega)
  rw [deterred_iff hb hb1 (by omega)] at h
  unfold kwFight
  simp only [h, ↓reduceIte]

/-- PROVED. Fighting with reputation `p ≥ b^(k−1)` (`k ≥ 2`), for certain, keeps the belief at `p`
and deters the next entrant. -/
theorem fight_keeps_deterrence {b p : ℝ} (hb : 0 < b) (hb1 : b < 1) {k : ℕ}
    (hk : 2 ≤ k) (hpk : b ^ (k - 1) ≤ p) :
    postFight p 1 = p ∧ entryPay b (kwFight b (k - 1) (postFight p 1)) ≤ 0 := by
  rw [postFight_one p]
  exact ⟨rfl, (deterred_iff hb hb1 (by omega)).mpr hpk⟩

/-- PROVED. After an accommodation the belief is `0`, and in every later round entry pays the
entrant `b > 0`. -/
theorem accommodate_invites {b p β : ℝ} (hb : 0 < b) {j : ℕ} :
    postAcc p β = 0 ∧ 0 < entryPay b (kwFight b j (postAcc p β)) := by
  rw [posterior_acc]
  refine ⟨rfl, ?_⟩
  rw [entryPay_eq]
  unfold kwFight
  have : ¬ b ^ (j - 1) ≤ 0 := not_le.mpr (pow_pos hb _)
  simp only [this, ↓reduceIte, zero_div, sub_zero]
  exact hb

/-- CONDITIONAL (superseded by `KrepsWilsonEq.incumbent_support`, which proves the normal type's
optimality in the constructed equilibrium; kept as the arithmetic step). The normal type's
incentive to mimic: fighting costs `1` now and, by
`fight_keeps_deterrence`, earns `a` next round (plus a continuation `c ≥ 0`); accommodating
earns `0` now and, by `accommodate_invites`, faces entry in every later round, worth `0` per
round if the normal type then accommodates (`ChainStore.chain_store` with accommodation
payoff `0`). The continuation values are premises; given them, fighting is strictly better
when `a > 1`. -/
theorem mimic_pays {a c : ℝ} (ha : 1 < a) (hc : 0 ≤ c) : 0 < -1 + (a + c) := by linarith

end Unification.Signalling.GameTheory.KrepsWilson

#print axioms Unification.Signalling.GameTheory.KrepsWilson.posterior_hits
#print axioms Unification.Signalling.GameTheory.KrepsWilson.beta_lt_one_iff
#print axioms Unification.Signalling.GameTheory.KrepsWilson.deterred_iff
#print axioms Unification.Signalling.GameTheory.KrepsWilson.entry_rounds
#print axioms Unification.Signalling.GameTheory.KrepsWilson.fights_early
#print axioms Unification.Signalling.GameTheory.KrepsWilson.fight_keeps_deterrence
#print axioms Unification.Signalling.GameTheory.KrepsWilson.accommodate_invites
