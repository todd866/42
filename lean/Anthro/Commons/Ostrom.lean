/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Commons.Tragedy

/-!
# Monitoring and sanctions on a common-pool resource

E. Ostrom (1990), *Governing the Commons: The Evolution of Institutions for Collective Action*,
Cambridge University Press, doi 10.1017/cbo9780511807763. Among the design principles Ostrom
found in long-enduring commons institutions are monitoring of users and graduated sanctions for
those who break the rules. The model below is a stylised monitored game, not Ostrom's own.

## The quota game

Users harvest under the linear model of `Anthro.Commons.Tragedy` (`K = a - c > 0`, `b > 0`,
`n ≥ 2` users). The community sets each user's quota at the rent-maximising share
`q* = K/(2bn)`. Taking more than `q*` is a violation. A violator is detected with probability `μ`;
a user who keeps to the quota is wrongly flagged with probability `ε` (monitoring error),
`0 ≤ ε < μ`. Detection (or a false flag) brings a sanction `s ≥ 0`. Payoffs are expected values.

* `deviation_gain_eq`: when the others keep to the quota, a user's gain from harvesting `x`
  instead of `q*` is `G - b·(x - x̂)²`, where `x̂ > q*` is the best over-harvest and
  `G = K²(n-1)²/(16·b·n²)` is the largest gain from breaking the quota (`G > 0` iff `n ≥ 2`).
* `quota_compliance_iff`: keeping to the quota is a Nash equilibrium (no user gains by any
  harvest) iff `G ≤ (μ - ε)·s`. Without monitoring errors (`ε = 0`) this is `μ·s ≥ G`.
* `minimal_sanction`: the least deterring sanction is `s_min = G/(μ - ε)`.

## Why the least deterring sanction beats a maximal one

With monitoring errors, users who keep the rules still expect to pay `ε·s`. Suppose a user takes
part in the managed commons only if that expected cost is at most the benefit `B` they get from
the commons being managed (a participation constraint).

* `regime_exists_iff`: some sanction both deters violation and keeps every user taking part iff
  `ε·G ≤ (μ - ε)·B`.
* `minimal_sanction_suffices`: whenever any sanction does both, `s_min` does.
* `workable_iff`: for `0 < ε < μ`, the workable sanctions are exactly `G/(μ-ε) ≤ s ≤ B/ε`; a
  maximal sanction above `B/ε` drives rule-keepers out however well it deters.
  `workable_game_iff` states the same in terms of the quota game's equilibrium.

The participation constraint is a NAMED PREMISE of the model: it is how `Workable` is defined,
not something derived.

"Graduated" in Ostrom's sense means sanctions that escalate with repeated offences; this file
models only the size of a single sanction. That escalation does better than a flat sanction of
the same deterrent power is a THESIS here.
-/

namespace Unification.Anthro.Commons.Ostrom

open Unification.Anthro.Commons

noncomputable section

variable {K b : ℝ} {n : ℕ}

/-- The rent-maximising quota per user, `K/(2bn)`. -/
def quota (K b : ℝ) (n : ℕ) : ℝ := K / (2 * b * n)

/-- The best over-harvest when the others keep to the quota, `q* + K(n-1)/(4bn)`. -/
def bestDeviation (K b : ℝ) (n : ℕ) : ℝ := quota K b n + K * (n - 1) / (4 * b * n)

/-- The largest gain from breaking the quota, `K²(n-1)²/(16·b·n²)`. -/
def maxGain (K b : ℝ) (n : ℕ) : ℝ := K ^ 2 * (n - 1) ^ 2 / (16 * b * n ^ 2)

/-- **Gain from deviating.** With the others at the quota (`b > 0`, `n ≥ 1`), harvesting `x`
instead of `q*` gains `G - b·(x - x̂)²`. -/
theorem deviation_gain_eq (hb : 0 < b) (hn : 1 ≤ n) (x : ℝ) :
    linPayoff K b x ((n - 1 : ℝ) * quota K b n) -
        linPayoff K b (quota K b n) ((n - 1 : ℝ) * quota K b n) =
      maxGain K b n - b * (x - bestDeviation K b n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold linPayoff bestDeviation quota maxGain
  field_simp
  ring

/-- `G > 0` iff `n ≥ 2` (for `K ≠ 0`, `b > 0`); and the best deviation exceeds the quota. -/
theorem maxGain_pos_iff (hK : K ≠ 0) (hb : 0 < b) (hn : 1 ≤ n) :
    0 < maxGain K b n ↔ 2 ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold maxGain
  rw [div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have : n = 1 := by omega
    subst this
    simp at h
  · intro h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    have : (0 : ℝ) < (n - 1) ^ 2 := by nlinarith
    positivity

theorem quota_lt_bestDeviation (hK : 0 < K) (hb : 0 < b) (hn : 2 ≤ n) :
    quota K b n < bestDeviation K b n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bestDeviation
  have : 0 < K * (n - 1) / (4 * b * n) := by
    apply div_pos (mul_pos hK (by linarith)) (by positivity)
  linarith

/-- Expected payoff with monitoring: a harvest above the quota is sanctioned with probability `μ`,
a harvest within it (wrongly) with probability `ε`. -/
def monitoredPayoff (K b : ℝ) (n : ℕ) (μ ε s x : ℝ) : ℝ :=
  linPayoff K b x ((n - 1 : ℝ) * quota K b n) -
    (if x ≤ quota K b n then ε else μ) * s

/-- **Compliance is an equilibrium iff the expected sanction covers the gain.** With `K > 0`,
`b > 0`, `n ≥ 2`, `s ≥ 0`: keeping to the quota is a Nash equilibrium of the monitored game iff
`G ≤ (μ - ε)·s`. -/
theorem quota_compliance_iff (hK : 0 < K) (hb : 0 < b) (hn : 2 ≤ n) {μ ε s : ℝ} :
    (∀ x, monitoredPayoff K b n μ ε s x ≤ monitoredPayoff K b n μ ε s (quota K b n)) ↔
      maxGain K b n ≤ (μ - ε) * s := by
  have hn1 : 1 ≤ n := by omega
  have hlt := quota_lt_bestDeviation hK hb hn
  constructor
  · intro h
    have h1 := h (bestDeviation K b n)
    have hd := deviation_gain_eq (K := K) hb hn1 (bestDeviation K b n)
    unfold monitoredPayoff at h1
    simp only [not_le.2 hlt, le_refl, ↓reduceIte] at h1
    rw [sub_self, sq, mul_zero, mul_zero, sub_zero] at hd
    nlinarith
  · intro hG x
    have hd := deviation_gain_eq (K := K) hb hn1 x
    unfold monitoredPayoff
    simp only [le_refl, ↓reduceIte]
    split_ifs with hx
    · -- within quota: payoff is no higher than at the quota
      have hsq : (bestDeviation K b n - quota K b n) ^ 2 ≤ (x - bestDeviation K b n) ^ 2 := by
        nlinarith
      have hG0 : maxGain K b n = b * (bestDeviation K b n - quota K b n) ^ 2 := by
        unfold maxGain bestDeviation
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
        field_simp
        ring
      nlinarith [mul_le_mul_of_nonneg_left hsq hb.le]
    · nlinarith [mul_nonneg hb.le (sq_nonneg (x - bestDeviation K b n))]

/-- **Minimal sanction.** With `ε < μ`, compliance is an equilibrium iff `s ≥ G/(μ - ε)`. -/
theorem minimal_sanction (hK : 0 < K) (hb : 0 < b) (hn : 2 ≤ n) {μ ε s : ℝ} (hεμ : ε < μ) :
    (∀ x, monitoredPayoff K b n μ ε s x ≤ monitoredPayoff K b n μ ε s (quota K b n)) ↔
      maxGain K b n / (μ - ε) ≤ s := by
  rw [quota_compliance_iff hK hb hn, div_le_iff₀ (by linarith), mul_comm]

/-! ## Participation and the size of the sanction -/

/-- A sanction deters (`G ≤ (μ - ε)s`) and keeps users taking part (`ε·s ≤ B`). -/
def Workable (G μ ε B s : ℝ) : Prop := G ≤ (μ - ε) * s ∧ ε * s ≤ B

/-- **A workable regime exists iff `ε·G ≤ (μ - ε)·B`** (`0 ≤ ε < μ`). -/
theorem regime_exists_iff {G μ ε B : ℝ} (hε : 0 ≤ ε) (hεμ : ε < μ) :
    (∃ s, Workable G μ ε B s) ↔ ε * G ≤ (μ - ε) * B := by
  have hd : 0 < μ - ε := by linarith
  constructor
  · rintro ⟨s, h1, h2⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 hε, mul_le_mul_of_nonneg_left h2 hd.le]
  · intro h
    refine ⟨G / (μ - ε), by rw [mul_div_cancel₀ _ hd.ne'], ?_⟩
    rw [mul_div_assoc', div_le_iff₀ hd]
    linarith

/-- **The least deterring sanction suffices whenever any sanction does.** -/
theorem minimal_sanction_suffices {G μ ε B : ℝ} (hε : 0 ≤ ε) (hεμ : ε < μ) {s : ℝ}
    (hs : Workable G μ ε B s) : Workable G μ ε B (G / (μ - ε)) := by
  have hd : 0 < μ - ε := by linarith
  obtain ⟨h1, h2⟩ := hs
  have hmin : G / (μ - ε) ≤ s := by rw [div_le_iff₀ hd]; linarith
  exact ⟨by rw [mul_div_cancel₀ _ hd.ne'], le_trans (mul_le_mul_of_nonneg_left hmin hε) h2⟩

/-- **Exactly which sanctions are workable.** With `0 < ε < μ`: `s` is workable iff
`G/(μ - ε) ≤ s ≤ B/ε`. Sanctions above `B/ε` drive rule-keepers out however well they deter. -/
theorem workable_iff {G μ ε B s : ℝ} (hε : 0 < ε) (hεμ : ε < μ) :
    Workable G μ ε B s ↔ G / (μ - ε) ≤ s ∧ s ≤ B / ε := by
  have hd : 0 < μ - ε := by linarith
  unfold Workable
  rw [div_le_iff₀ hd, le_div_iff₀ hε, mul_comm s, mul_comm ε]

/-- **The same, in the quota game.** With `K > 0`, `b > 0`, `n ≥ 2`: a sanction is workable for
the gain `G = maxGain` iff keeping to the quota is a Nash equilibrium of the monitored game and
rule-keepers' expected sanction `ε·s` is at most `B`. -/
theorem workable_game_iff (hK : 0 < K) (hb : 0 < b) (hn : 2 ≤ n) {μ ε B s : ℝ} :
    Workable (maxGain K b n) μ ε B s ↔
      (∀ x, monitoredPayoff K b n μ ε s x ≤ monitoredPayoff K b n μ ε s (quota K b n)) ∧
        ε * s ≤ B := by
  rw [quota_compliance_iff hK hb hn]
  rfl

end

end Unification.Anthro.Commons.Ostrom


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
