/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Becker
import FortyTwo.Law.Enforcement.Reputation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Enforcement is expensive even when everybody complies

Under full compliance nobody offends, so no fine is ever collected; yet compliance is only an
equilibrium because the expected sanction covers the largest gain, and that needs a detection
probability bounded away from zero, which has to be paid for. Informal arrangements that need no
monitor avoid the bill.

## Results

* `compliant_iff`: with persons `i` facing gains `g i`, everybody complying is each person's best
  response (a Nash equilibrium, since choices do not interact) iff `g i ≤ p·f` for all `i`.
* `compliance_cost_floor`: in every feasible compliant policy, fine revenue is exactly `0`, while
  for each person `i` the policing cost is at least `c (g i / W)`; if some `g i > 0` and policing
  nothing costs nothing (`c 0 = 0`), the cost is strictly positive. The bill is paid although nobody
  offends.
* `relational_keeps_iff`: in a repeated relationship (keep earns `b` a period; cheating earns
  `b + g` once and ends the relationship; a formal sanction `f` follows with probability `p`),
  keeping faith is optimal among all plans iff `g ≤ p·f + δ·b/(1 - δ)`. The future of the
  relationship counts exactly like an expected sanction.
* `reputation_substitutes`: if `(1 - δ)·g ≤ δ·b` the relationship is self-enforcing and the zero
  policy (`p = 0`, no monitor) suffices; otherwise every feasible policy that keeps faith optimal has
  `p ≥ (g - δb/(1 - δ))/W > 0`, and so costs strictly more than `c 0`.

NAMED PREMISE: in the relationship the partner observes a cheat at no cost (no monitor needed).
The case of a sanction larger than the cheat's stage payoff (`p·f > b + g`) is excluded by
hypothesis in `relational_keeps_iff` (the engine in `Reputation` uses nonnegative payoffs).
-/

namespace FortyTwo.Law.Enforcement.Compliance

open FortyTwo.Law.Enforcement.Becker FortyTwo.Law.Enforcement.Reputation

noncomputable section

/-- DEFINITION. Nobody commits the offence. -/
def Compliant {ι : Type*} (g : ι → ℝ) (p f : ℝ) : Prop := ∀ i, ¬ Commits (g i) p f

/-- PROVED. Everybody complies iff the expected sanction covers every person's gain. -/
theorem compliant_iff {ι : Type*} (g : ι → ℝ) (p f : ℝ) :
    Compliant g p f ↔ ∀ i, g i ≤ p * f := by
  unfold Compliant Commits
  simp only [not_lt]

/-- DEFINITION. Expected fine revenue: each person who commits pays `p·f` in expectation. -/
def revenue {ι : Type*} [Fintype ι] (g : ι → ℝ) (p f : ℝ) : ℝ :=
  open Classical in ∑ i, if Commits (g i) p f then p * f else 0

/-- **PROVED. Under full compliance the policing bill is paid although no fine is collected.**
For a strictly increasing policing cost `c` on `[0, 1]` and wealth cap `W > 0`: in every feasible
compliant policy, expected fine revenue is `0`; for every person `i` with `0 ≤ g i ≤ W` the cost is
at least `c (g i / W)`; and if `g i > 0` and `c 0 = 0`, the cost is strictly positive. -/
theorem compliance_cost_floor {ι : Type*} [Fintype ι] {c : ℝ → ℝ}
    (hc : StrictMonoOn c (Set.Icc 0 1)) {g : ι → ℝ} {W p f : ℝ} (hW : 0 < W)
    (hfeas : Feasible W p f) (hcomp : Compliant g p f) :
    revenue g p f = 0 ∧
      ∀ i, 0 ≤ g i → g i ≤ W → c (g i / W) ≤ c p ∧ (0 < g i → c 0 = 0 → 0 < c p) := by
  obtain ⟨hp0, hp1, hf0, hfW⟩ := hfeas
  refine ⟨?_, fun i hg0 hgW => ?_⟩
  · unfold revenue
    exact Finset.sum_eq_zero fun i _ => by simp [hcomp i]
  · have hgi := (compliant_iff g p f).1 hcomp i
    have hpW : g i ≤ p * W := hgi.trans (mul_le_mul_of_nonneg_left hfW hp0)
    have hq0 : 0 ≤ g i / W := div_nonneg hg0 hW.le
    have hq1 : g i / W ≤ 1 := (div_le_one hW).2 hgW
    have hq : g i / W ≤ p := (div_le_iff₀ hW).2 hpW
    refine ⟨hc.monotoneOn ⟨hq0, hq1⟩ ⟨hp0, hp1⟩ hq, fun hpos hc0 => ?_⟩
    have hqpos : 0 < g i / W := div_pos hpos hW
    have := hc ⟨le_rfl, zero_le_one⟩ ⟨hp0, hp1⟩ (hqpos.trans_le hq)
    linarith

/-- DEFINITION. The relationship with a formal sanction: keep `(b, δ)`, cheat `(b + g - p·f, 0)`. -/
def relation (b g δ p f : ℝ) : Problem := ⟨b, δ, b + g - p * f, 0⟩

/-- **PROVED. The future of a relationship counts like an expected sanction.** With `b ≥ 0`,
`0 ≤ δ < 1` and `p·f ≤ b + g`, keeping faith is optimal among all plans iff
`g ≤ p·f + δ·b/(1 - δ)`. -/
theorem relational_keeps_iff {b g δ p f : ℝ} (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hpf : p * f ≤ b + g) :
    (∀ plan, (relation b g δ p f).value plan ≤ (relation b g δ p f).value Problem.keepAlways) ↔
      g ≤ p * f + δ * b / (1 - δ) := by
  rw [Problem.keep_optimal_iff ⟨hb, by show 0 ≤ b + g - p * f; linarith, hδ0, hδ1, le_rfl,
    zero_lt_one⟩]
  show b + g - p * f ≤ (1 - 0) * (b / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  have e : b / (1 - δ) = b + δ * b / (1 - δ) := by field_simp; ring
  rw [sub_zero, one_mul, e]
  constructor <;> intro h <;> linarith

/-- **PROVED. Reputation substitutes for policing.** Take `b > 0`, `g ≥ 0`, `0 ≤ δ < 1`,
`W > 0`, and a policing cost `c` strictly increasing on `[0, 1]`.
1. If `(1 - δ)·g ≤ δ·b`, the zero policy (`p = 0`, any fine) keeps faith optimal: no monitor.
2. If `(1 - δ)·g > δ·b`, every feasible policy with `p·f ≤ b + g` that keeps faith optimal has
   `p ≥ (g - δb/(1 - δ))/W > 0`, and therefore `c 0 < c p`. -/
theorem reputation_substitutes {b g δ W : ℝ} {c : ℝ → ℝ} (hc : StrictMonoOn c (Set.Icc 0 1))
    (hb : 0 < b) (hg : 0 ≤ g) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hW : 0 < W) :
    ((1 - δ) * g ≤ δ * b →
        ∀ f, ∀ plan, (relation b g δ 0 f).value plan ≤
          (relation b g δ 0 f).value Problem.keepAlways) ∧
      (δ * b < (1 - δ) * g → ∀ p f, Feasible W p f → p * f ≤ b + g →
        (∀ plan, (relation b g δ p f).value plan ≤
          (relation b g δ p f).value Problem.keepAlways) →
        (g - δ * b / (1 - δ)) / W ≤ p ∧ 0 < p ∧ c 0 < c p) := by
  have h1 : 0 < 1 - δ := by linarith
  refine ⟨fun hself f => ?_, fun hneed p f hfeas hpf hkeep => ?_⟩
  · refine (relational_keeps_iff hb.le hδ0 hδ1 (by simp; linarith)).2 ?_
    rw [zero_mul, zero_add, le_div_iff₀ h1]
    linarith
  · obtain ⟨hp0, hp1, hf0, hfW⟩ := hfeas
    have hk := (relational_keeps_iff hb.le hδ0 hδ1 hpf).1 hkeep
    have hgap : 0 < g - δ * b / (1 - δ) := by
      rw [sub_pos, div_lt_iff₀ h1]; linarith
    have hpW : g - δ * b / (1 - δ) ≤ p * W :=
      by nlinarith [mul_le_mul_of_nonneg_left hfW hp0]
    have hq : (g - δ * b / (1 - δ)) / W ≤ p := (div_le_iff₀ hW).2 hpW
    have hp : 0 < p := lt_of_lt_of_le (div_pos hgap hW) hq
    exact ⟨hq, hp, hc ⟨le_rfl, zero_le_one⟩ ⟨hp0, hp1⟩ hp⟩

end

end FortyTwo.Law.Enforcement.Compliance
