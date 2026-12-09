/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Exit, voice and loyalty (stylised)

A. O. Hirschman (1970), *Exit, Voice, and Loyalty: Responses to Decline in Firms, Organizations,
and States*, Cambridge, MA: Harvard University Press. A member of a group (a village, a chief's
following, a congregation) faces a quality decline `δ ≥ 0`. Payoffs, measured from the
pre-decline level:

* stay silent: `λ - δ`, where `λ ≥ 0` is a loyalty premium for remaining a member;
* voice: `λ - c - (1 - π)·δ`: pay the cost `c` of protest, which restores quality with
  probability `π`; the member stays;
* exit: `-e`: pay the exit cost `e` and recover pre-decline quality elsewhere.

## Results

* `stay_best_iff`, `voice_best_iff`, `exit_best_iff`: the exact regions where each option is
  strictly best.
* `exit_best_iff_threshold`: for `π < 1`, exit is strictly best iff
  `δ > max (e + λ) ((e + λ - c)/(1 - π))`; `exitThreshold_strictMono_loyalty`,
  `exitThreshold_strictMono_cost`: loyalty and exit cost both strictly raise that threshold
  (loyalty delays exit).
* `voice_best_iff_window`: for `0 < π < 1` voice is strictly best iff
  `c/π < δ < (e + λ - c)/(1 - π)`; `voice_window_nonempty_iff`: some decline makes voice
  strictly best iff `c < π·(e + λ)`; `voice_best_mono_exitCost`: raising the exit cost never moves a member out of
  voice, and `exit_best_anti_exitCost`: never into exit.
* `circumscribed_no_exit`: if `e ≥ δ - λ`, exit is not strictly best; when voice is also futile
  (`π·δ < c`) and `e > δ - λ`, staying silent is strictly best (`circumscribed_stays`). Reading `e` as Carneiro's
  circumscription (land and neighbours closing the way out) is THESIS.
-/

namespace Unification.Anthro.Legibility.ExitVoice

noncomputable section

/-- Parameters: decline `δ`, exit cost `e`, voice cost `c`, voice success probability `π`,
loyalty premium `λ`. -/
structure Params where
  δ : ℝ
  e : ℝ
  c : ℝ
  π : ℝ
  lam : ℝ

variable (p : Params)

def uStay : ℝ := p.lam - p.δ
def uVoice : ℝ := p.lam - p.c - (1 - p.π) * p.δ
def uExit : ℝ := -p.e

def StayBest : Prop := uVoice p < uStay p ∧ uExit p < uStay p
def VoiceBest : Prop := uStay p < uVoice p ∧ uExit p < uVoice p
def ExitBest : Prop := uStay p < uExit p ∧ uVoice p < uExit p

/-- **Stay region.** -/
theorem stay_best_iff : StayBest p ↔ p.π * p.δ < p.c ∧ p.δ < p.e + p.lam := by
  unfold StayBest uStay uVoice uExit
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Voice region.** -/
theorem voice_best_iff :
    VoiceBest p ↔ p.c < p.π * p.δ ∧ p.c + (1 - p.π) * p.δ < p.e + p.lam := by
  unfold VoiceBest uStay uVoice uExit
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Exit region.** -/
theorem exit_best_iff :
    ExitBest p ↔ p.e + p.lam < p.δ ∧ p.e + p.lam < p.c + (1 - p.π) * p.δ := by
  unfold ExitBest uStay uVoice uExit
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The decline beyond which exit is strictly best (for `π < 1`). -/
def exitThreshold : ℝ := max (p.e + p.lam) ((p.e + p.lam - p.c) / (1 - p.π))

/-- **Exact exit threshold.** -/
theorem exit_best_iff_threshold (hπ : p.π < 1) : ExitBest p ↔ exitThreshold p < p.δ := by
  have h1 : 0 < 1 - p.π := by linarith
  rw [exit_best_iff, exitThreshold, max_lt_iff, div_lt_iff₀ h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Loyalty delays exit**: a larger loyalty premium strictly raises the exit threshold. -/
theorem exitThreshold_strictMono_loyalty (hπ : p.π < 1) {lam' : ℝ} (h : p.lam < lam') :
    exitThreshold p < exitThreshold { p with lam := lam' } := by
  have h1 : 0 < 1 - p.π := by linarith
  unfold exitThreshold
  simp only
  apply max_lt_max (by linarith)
  exact div_lt_div_of_pos_right (by linarith) h1

/-- **A higher exit cost delays exit** in the same way. -/
theorem exitThreshold_strictMono_cost (hπ : p.π < 1) {e' : ℝ} (h : p.e < e') :
    exitThreshold p < exitThreshold { p with e := e' } := by
  have h1 : 0 < 1 - p.π := by linarith
  unfold exitThreshold
  simp only
  apply max_lt_max (by linarith)
  exact div_lt_div_of_pos_right (by linarith) h1

/-- **A higher exit cost expands voice**: if voice is strictly best at `e`, it is at `e' ≥ e`. -/
theorem voice_best_mono_exitCost {e' : ℝ} (he : p.e ≤ e') (h : VoiceBest p) :
    VoiceBest { p with e := e' } := by
  rw [voice_best_iff] at h ⊢
  exact ⟨h.1, by simp only; linarith [h.2]⟩

/-- ... and shrinks exit: if exit is strictly best at `e' ≥ e`, it is at `e`. -/
theorem exit_best_anti_exitCost {e' : ℝ} (he : p.e ≤ e') (h : ExitBest { p with e := e' }) :
    ExitBest p := by
  rw [exit_best_iff] at h ⊢
  simp only at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **When voice is ever used.** For `0 < π < 1`, some decline `δ` makes voice strictly best iff
`c < π·(e + λ)`. The window itself is `voice_best_iff_window`. -/
theorem voice_window_nonempty_iff (hπ0 : 0 < p.π) (hπ1 : p.π < 1) :
    (∃ δ : ℝ, VoiceBest { p with δ := δ }) ↔ p.c < p.π * (p.e + p.lam) := by
  have h1 : 0 < 1 - p.π := by linarith
  constructor
  · rintro ⟨δ, h⟩
    rw [voice_best_iff] at h
    simp only at h
    nlinarith [h.1, h.2, mul_lt_mul_of_pos_left h.2 hπ0]
  · intro h
    refine ⟨p.c / p.π + ((p.e + p.lam - p.c) / (1 - p.π) - p.c / p.π) / 2, ?_⟩
    rw [voice_best_iff]
    simp only
    have hgap : p.c / p.π < (p.e + p.lam - p.c) / (1 - p.π) := by
      rw [div_lt_div_iff₀ hπ0 h1]; nlinarith
    constructor
    · rw [← div_lt_iff₀' hπ0]; linarith
    · have : p.c / p.π + ((p.e + p.lam - p.c) / (1 - p.π) - p.c / p.π) / 2 <
          (p.e + p.lam - p.c) / (1 - p.π) := by linarith
      rw [lt_div_iff₀ h1] at this
      linarith

/-- **The voice window.** For `0 < π < 1`, voice is strictly best iff
`c/π < δ < (e + λ - c)/(1 - π)`. -/
theorem voice_best_iff_window (hπ0 : 0 < p.π) (hπ1 : p.π < 1) :
    VoiceBest p ↔ p.c / p.π < p.δ ∧ p.δ < (p.e + p.lam - p.c) / (1 - p.π) := by
  have h1 : 0 < 1 - p.π := by linarith
  rw [voice_best_iff, div_lt_iff₀ hπ0, lt_div_iff₀ h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Circumscription closes exit**: if `e ≥ δ - λ`, exit is not strictly best. -/
theorem circumscribed_no_exit (he : p.δ - p.lam ≤ p.e) : ¬ ExitBest p := by
  rw [exit_best_iff]
  rintro ⟨h, _⟩
  linarith

/-- **... and with voice futile, the member stays.** If `π·δ < c` and `e > δ - λ`, staying
silent is strictly best. -/
theorem circumscribed_stays (hv : p.π * p.δ < p.c) (he : p.δ - p.lam < p.e) : StayBest p :=
  (stay_best_iff p).2 ⟨hv, by linarith⟩

/-- Witness: decline 1, exit cost 1, voice cost 0.1, success 1/2, no loyalty: voice is best;
the same member with exit cost 0 exits. -/
theorem witness :
    VoiceBest ⟨1, 1, 1/10, 1/2, 0⟩ ∧ ExitBest ⟨1, 0, 1/10, 1/2, 0⟩ := by
  rw [voice_best_iff, exit_best_iff]
  norm_num

end

end Unification.Anthro.Legibility.ExitVoice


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
