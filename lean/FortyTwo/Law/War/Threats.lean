/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.War.Balance

/-!
# Credible threats and winning without fighting

T. C. Schelling, *The Strategy of Conflict* (1960) and *Arms and Influence* (1966) [verify];
Sun Tzu, *The Art of War*, trans. L. Giles (1910) [verify]. Stylised. Two leaders (persons) divide
a good of size `1`.

## Credible threats shift the split (Schelling)

Split by the Nash bargaining solution with disagreement payoffs `d₁, d₂` (NAMED PREMISE): leader
1 receives `x* = (1 + d₁ - d₂)/2` (`nash_share`). Without a credible threat the disagreement point
is the status quo `(s₁, s₂)`; a credible commitment to fight if no deal is reached replaces it
with the war payoffs `(p - c₁, 1 - p - c₂)` (DEFINITION).

* `threat_shift` (PROVED): the split moves by exactly half the change in the difference of the
  disagreement payoffs.
* `threat_no_war` (PROVED): with `c₁ + c₂ > 0`, the Nash split at the war disagreement point
  gives each leader strictly more than his war payoff. (No path of play is modelled.)
* `commitment_takes_range` (ILLUSTRATION, algebra): leader 2 accepts `x` iff `x ≤ p + c₂`, and
  `(p + c₂) - (p - c₁) = c₁ + c₂`. Reading (THESIS): a leader who can commit first to a
  take-it-or-leave-it demand takes the top of the range; no first move is modelled.

## Sun Tzu, stylised

* `win_without_fighting` (ILLUSTRATION, algebra): securing by threat the outcome a victorious war
  would bring is worth exactly `c₁` more than winning the war.
* `detach_ally_shift`, `detach_flips_iff` (PROVED): detaching power `j` from the coalition against
  power `i` (in `Balance`) lowers the opposing total by exactly `x j`; the leader of `i`, deterred
  before, attacks afterwards iff `others i - x j < x i ≤ others i`.
* `deception_pays_iff`, `separating_iff` (ILLUSTRATION): in a costly-signal model, a weak leader gains by
  posing as strong iff the concession to the strong exceeds the weak's signalling cost, which is
  exactly when separation fails: deception pays only in a pooling world.
-/

namespace FortyTwo.Law.War.Threats

/-- **DEFINITION. Nash share of leader 1** with disagreement payoffs `d₁, d₂`. -/
noncomputable def nashShare (d₁ d₂ : ℝ) : ℝ := (1 + d₁ - d₂) / 2

/-- **PROVED. The Nash share maximises the Nash product.** -/
theorem nash_share (d₁ d₂ x : ℝ) :
    (x - d₁) * (1 - x - d₂) ≤ (nashShare d₁ d₂ - d₁) * (1 - nashShare d₁ d₂ - d₂) := by
  unfold nashShare; nlinarith [sq_nonneg (x - (1 + d₁ - d₂) / 2)]

/-- **PROVED. A credible threat shifts the split by exactly its effect on the disagreement
point.** -/
theorem threat_shift (s₁ s₂ p c₁ c₂ : ℝ) :
    nashShare (p - c₁) (1 - p - c₂) - nashShare s₁ s₂ =
      (((p - c₁) - s₁) - ((1 - p - c₂) - s₂)) / 2 := by
  unfold nashShare; ring

/-- **PROVED. The threat split beats war for both.** With `c₁ + c₂ > 0`, the Nash split at the war
disagreement point gives each leader strictly more than war (each gains `(c₁ + c₂)/2`). -/
theorem threat_no_war {p c₁ c₂ : ℝ} (h : 0 < c₁ + c₂) :
    p - c₁ < nashShare (p - c₁) (1 - p - c₂) ∧
      1 - p - c₂ < 1 - nashShare (p - c₁) (1 - p - c₂) := by
  unfold nashShare; constructor <;> linarith

/-- **ILLUSTRATION (algebra).** Leader 2 accepts a demand `x` iff `1 - x ≥ 1 - p - c₂`, i.e.
`x ≤ p + c₂`; and `p + c₂` exceeds leader 1's war payoff by exactly `c₁ + c₂`. No first move is
modelled. -/
theorem commitment_takes_range {p c₁ c₂ x : ℝ} :
    (1 - p - c₂ ≤ 1 - x ↔ x ≤ p + c₂) ∧ (p + c₂) - (p - c₁) = c₁ + c₂ := by
  constructor
  · constructor <;> intro h <;> linarith
  · ring

/-- **ILLUSTRATION (algebra). Winning without fighting.** Obtaining by threat the prize `v` that
victory would bring is worth `v`; winning it by war is worth `v - c₁`. The difference is exactly
`c₁`. -/
theorem win_without_fighting (v c₁ : ℝ) : v - (v - c₁) = c₁ := by ring

open FortyTwo.Law.War.Balance Finset in
/-- **PROVED. Detaching an ally.** Removing `j ≠ i` from the coalition against `i` lowers the
opposing total by exactly `x j`. -/
theorem detach_ally_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) {i j : ι}
    (hij : j ≠ i) : ∑ k ∈ (univ.erase i).erase j, x k = others x i - x j := by
  unfold others
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ j⟩)]
  ring

open FortyTwo.Law.War.Balance Finset in
/-- **PROVED. When detaching an ally flips deterrence.** The leader of `i` is deterred by the full
coalition but attacks the coalition without `j` iff `others i - x j < x i ≤ others i`. -/
theorem detach_flips_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) {i j : ι}
    (hij : j ≠ i) :
    (¬ Attacks x i ∧ ∑ k ∈ (univ.erase i).erase j, x k < x i) ↔
      others x i - x j < x i ∧ x i ≤ others x i := by
  rw [detach_ally_shift x hij]
  unfold Attacks
  rw [not_lt]
  exact and_comm

/-- **DEFINITION. Costly signalling of strength.** A leader shown as strong receives the
concession `R`; showing strength costs the strong type `sS` and the weak type `sW`. -/
def Separating (R sS sW : ℝ) : Prop := sS ≤ R ∧ R ≤ sW

/-- **ILLUSTRATION (algebra). Deception pays iff the concession exceeds the weak type's cost.** -/
theorem deception_pays_iff {R sW : ℝ} : 0 < R - sW ↔ sW < R := by
  constructor <;> intro h <;> linarith

/-- **ILLUSTRATION (unfolding). Deception pays only where separation fails.** If the strong type is willing to
signal (`sS ≤ R`), the profile is separating iff misrepresentation by the weak does not pay. -/
theorem separating_iff {R sS sW : ℝ} (hS : sS ≤ R) : Separating R sS sW ↔ ¬ (0 < R - sW) := by
  unfold Separating
  rw [deception_pays_iff, not_lt]
  exact ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩

end FortyTwo.Law.War.Threats
