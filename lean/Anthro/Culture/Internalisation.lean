/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Internalised norms and external sanctions

Gintis (2003, *The hitchhiker's guide to altruism: gene–culture coevolution, and the
internalization of norms*, Journal of Theoretical Biology 220, 407–418 [verify]) on
internalised norms; E. Ostrom (1990, *Governing the Commons*) on monitoring and sanctions.

## Model (DEFINITION)

The notation follows the monitored-commons model on the `commons` branch
(`Anthro.Commons.Ostrom`), restated here so this module stands alone:

* `G > 0`: the largest gain from breaking the rule;
* `μ`: probability that a violation is detected; `ε`: probability that a rule-keeper is
  wrongly flagged, `0 ≤ ε < μ`;
* `s ≥ 0`: the sanction on detection (or false flag);
* `B ≥ 0`: the most a rule-keeper will pay in expected false sanctions and still take part.

New here: a person who has internalised the norm bears a private cost `h ≥ 0` whenever they
break it, detected or not (guilt, shame, loss of self-regard). Keeping the rule is a best reply
iff `G - h ≤ (μ - ε) s` (`Comply`). The regime is workable iff it deters and keeps rule-keepers
taking part: `Comply` and `ε s ≤ B` (`Workable`). With `h = 0` these are the external-only
conditions.

## Main results (PROVED unless marked)

* `internal_alone`: if `h ≥ G`, the rule is kept with no sanction at all, at any monitoring.
* `min_monitoring_iff`: with sanction `s > 0`, the rule is kept iff `μ ≥ ε + (G - h)/s`.
  `monitoring_saving` (ILLUSTRATION, algebra): internalisation lowers the monitoring needed by
  exactly `h/s`.
* `window_iff`: for `0 < ε < μ`, the workable sanctions are exactly those with `0 ≤ s` and
  `(G - h)/(μ - ε) ≤ s ≤ B/ε`; internalisation moves the lower end down by `h/(μ - ε)`.
* `regime_exists_iff`: for `h ≤ G`, some workable sanction exists iff
  `ε (G - h) ≤ (μ - ε) B`. With `h = 0` this is the external-only condition `ε G ≤ (μ - ε) B`.
* `internalisation_rescues`: if external sanctions alone cannot work (`(μ - ε) B < ε G`) and
  `h ≥ G - (μ - ε) B / ε`, internalisation makes a workable regime exist.
-/

namespace Anthro.Culture.Internalisation

/-- DEFINITION. Keeping the rule is a best reply. -/
def Comply (G h μ ε s : ℝ) : Prop := G - h ≤ (μ - ε) * s

/-- DEFINITION. The regime deters and keeps rule-keepers taking part. -/
def Workable (G h μ ε s B : ℝ) : Prop := 0 ≤ s ∧ Comply G h μ ε s ∧ ε * s ≤ B

/-- PROVED. If the internal cost is at least the gain (`G ≤ h`), the rule is kept with no
sanction, at any monitoring. -/
theorem internal_alone {G h : ℝ} (hh : G ≤ h) (μ ε : ℝ) : Comply G h μ ε 0 := by
  unfold Comply; simp; linarith

/-- PROVED. With `s > 0`, the rule is kept iff `μ ≥ ε + (G - h)/s`. -/
theorem min_monitoring_iff {G h μ ε s : ℝ} (hs : 0 < s) :
    Comply G h μ ε s ↔ ε + (G - h) / s ≤ μ := by
  unfold Comply
  rw [← le_sub_iff_add_le', div_le_iff₀ hs]

/-- ILLUSTRATION (algebra). Internalisation lowers the monitoring threshold by exactly `h/s`. -/
theorem monitoring_saving (G h ε s : ℝ) :
    (ε + (G - 0) / s) - (ε + (G - h) / s) = h / s := by
  ring

/-- PROVED. For `0 < ε < μ`, the workable sanctions are exactly those with `0 ≤ s` and
`(G - h)/(μ - ε) ≤ s ≤ B/ε`. -/
theorem window_iff {G h μ ε s B : ℝ} (hε : 0 < ε) (hεμ : ε < μ) :
    Workable G h μ ε s B ↔ 0 ≤ s ∧ (G - h) / (μ - ε) ≤ s ∧ s ≤ B / ε := by
  unfold Workable Comply
  have hd : 0 < μ - ε := by linarith
  rw [div_le_iff₀ hd, le_div_iff₀ hε]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, by linarith, by linarith⟩

/-- PROVED. For `0 < ε < μ`, `0 ≤ B` and `h ≤ G`, some workable sanction exists iff
`ε (G - h) ≤ (μ - ε) B`. -/
theorem regime_exists_iff {G h μ ε B : ℝ} (hε : 0 < ε) (hεμ : ε < μ) (hhG : h ≤ G) :
    (∃ s, Workable G h μ ε s B) ↔ ε * (G - h) ≤ (μ - ε) * B := by
  have hd : 0 < μ - ε := by linarith
  constructor
  · rintro ⟨s, h0, h1, h2⟩
    unfold Comply at h1
    nlinarith
  · intro hc
    refine ⟨(G - h) / (μ - ε), div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · unfold Comply; rw [mul_div_cancel₀ _ hd.ne']
    · rw [← mul_div_assoc, div_le_iff₀ hd]; linarith

/-- PROVED. If external sanctions alone cannot work (`(μ - ε) B < ε G`) but the internal cost
satisfies `G - (μ - ε) B / ε ≤ h ≤ G`, a workable regime exists with internalisation and none
exists without it. -/
theorem internalisation_rescues {G h μ ε B : ℝ} (hε : 0 < ε) (hεμ : ε < μ) (hG : 0 ≤ G)
    (hext : (μ - ε) * B < ε * G) (hh : G - (μ - ε) * B / ε ≤ h) (hhG : h ≤ G) :
    (∃ s, Workable G h μ ε s B) ∧ ¬ ∃ s, Workable G 0 μ ε s B := by
  refine ⟨(regime_exists_iff hε hεμ hhG).mpr ?_, fun hex => ?_⟩
  · have : G - h ≤ (μ - ε) * B / ε := by linarith
    rw [le_div_iff₀ hε] at this
    linarith
  · have := (regime_exists_iff hε hεμ hG).mp hex
    simp only [sub_zero] at this
    linarith

end Anthro.Culture.Internalisation
