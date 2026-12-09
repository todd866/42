/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Credibility-enhancing displays (stylised)

J. Henrich (2009), "The evolution of costly displays, cooperation and religion: credibility
enhancing displays and their implications for cultural evolution", *Evolution and Human
Behavior* 30(4):244–260, doi 10.1016/j.evolhumbehav.2009.03.005. Only the incentive and
transmission structure is modelled.

Two beliefs. Holders of belief `A` back it with a costly display `d ≥ 0` (a fast, a gift, an
observance that costs them); holders of belief `W` state it in words only. A learner copies a
model with weight proportional to the model's success, then adopts the model's belief with some
probability:

* success: `1 - γ·d` for an `A` model (the display costs it), `1` for a `W` model;
* adoption: `π + β·d` from an `A` model **if the display is credible**, `π` otherwise, and `π`
  from a `W` model. These are probabilities only where `π + β·d ≤ 1` (a NAMED PREMISE on the
  parameters used; otherwise read them as adoption weights). A display is credible iff `d > g`, where `g` is what a model who does not
  hold the belief would gain from persuading a learner: a smaller display could be faked.

The transmission rate of `A` per model is `(1 - γ·d)·adoptA`, of `W` is `π`.

## Results

* `rateA_gt_iff`: for `0 < π`, `0 < β`, `0 < γ`, `0 ≤ g` and a display `d ≥ 0`, belief `A`
  out-transmits `W` iff
  `g < d < 1/γ - π/β`: the display must be costly enough to be credible and cheap enough not to
  ruin the displayer. `window_nonempty_iff`: such `d` exists iff `g < 1/γ - π/β`.
* `replicator_step`, `resists_invasion_iff`: under the replicator step
  `x' = x·r_A / (x·r_A + (1-x)·r_W)` with positive rates, the share of `A` rises at every
  interior `x` iff `r_A > r_W`; so (when `A`'s rate is positive) the share of `A` holders rises
  against words-only `W` exactly in the window (`cred_resists_iff`).

Readings (that religious beliefs backed by costly practice spread and persist where words alone
would not, and that leaders' displays matter) are THESIS.
-/

namespace Unification.Anthro.Ritual.CRED

noncomputable section

/-- Parameters: baseline adoption `π`, adoption gain per unit display `β`, success cost per unit
display `γ`, faking gain `g`. -/
structure Params where
  π : ℝ
  β : ℝ
  γ : ℝ
  g : ℝ

variable (p : Params)

open Classical in
/-- Adoption probability from an `A` model displaying `d`. -/
def adoptA (d : ℝ) : ℝ := if p.g < d then p.π + p.β * d else p.π

/-- Transmission rate of `A`. -/
def rateA (d : ℝ) : ℝ := (1 - p.γ * d) * adoptA p d

/-- Transmission rate of `W`. -/
def rateW : ℝ := p.π

/-- **The CRED window.** -/
theorem rateA_gt_iff (hπ : 0 < p.π) (hβ : 0 < p.β) (hγ : 0 < p.γ) (hg : 0 ≤ p.g) {d : ℝ}
    (hd0 : 0 ≤ d) :
    rateW p < rateA p d ↔ p.g < d ∧ d < 1 / p.γ - p.π / p.β := by
  unfold rateA rateW adoptA
  split_ifs with hd
  · have hd0 : 0 < d := lt_of_le_of_lt hg hd
    have key : 1 / p.γ - p.π / p.β = (p.β - p.γ * p.π) / (p.γ * p.β) := by
      field_simp
    rw [key, lt_div_iff₀ (mul_pos hγ hβ)]
    constructor
    · intro h
      refine ⟨hd, ?_⟩
      have : 0 < d * (p.β - p.γ * p.π - p.γ * p.β * d) := by nlinarith
      have := (pos_iff_pos_of_mul_pos this).1 hd0
      nlinarith
    · rintro ⟨_, h⟩
      have : 0 < d * (p.β - p.γ * p.π - p.γ * p.β * d) := mul_pos hd0 (by nlinarith)
      nlinarith
  · constructor
    · intro h
      exfalso
      nlinarith [mul_nonneg hγ.le hd0]
    · rintro ⟨h, _⟩; exact absurd h hd

/-- **When the window exists.** -/
theorem window_nonempty_iff (hπ : 0 < p.π) (hβ : 0 < p.β) (hγ : 0 < p.γ) (hg : 0 ≤ p.g) :
    (∃ d, 0 ≤ d ∧ rateW p < rateA p d) ↔ p.g < 1 / p.γ - p.π / p.β := by
  constructor
  · rintro ⟨d, hd0, h⟩
    obtain ⟨h1, h2⟩ := (rateA_gt_iff p hπ hβ hγ hg hd0).1 h
    linarith
  · intro h
    have hd0 : 0 ≤ (p.g + (1 / p.γ - p.π / p.β)) / 2 := by linarith
    exact ⟨_, hd0, (rateA_gt_iff p hπ hβ hγ hg hd0).2 ⟨by linarith, by linarith⟩⟩

/-! ## Replicator step -/

/-- Share of `A` holders after one round of transmission. -/
def step (rA rW x : ℝ) : ℝ := x * rA / (x * rA + (1 - x) * rW)

/-- The change in share. -/
theorem replicator_step {rA rW x : ℝ} (hA : 0 < rA) (hW : 0 < rW) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    step rA rW x - x = x * (1 - x) * (rA - rW) / (x * rA + (1 - x) * rW) := by
  have hden : 0 < x * rA + (1 - x) * rW := by
    rcases eq_or_lt_of_le hx0 with h | h
    · subst h; simp; exact hW
    · nlinarith [mul_pos h hA, mul_nonneg (sub_nonneg.2 hx1) hW.le]
  unfold step
  field_simp
  ring

/-- **Resisting invasion.** For positive rates: the share of `A` rises at every interior `x`
iff `r_A > r_W`. -/
theorem resists_invasion_iff {rA rW : ℝ} (hA : 0 < rA) (hW : 0 < rW) :
    (∀ x, 0 < x → x < 1 → x < step rA rW x) ↔ rW < rA := by
  have hden : ∀ x, 0 < x → x < 1 → 0 < x * rA + (1 - x) * rW := fun x h0 h1 => by
    nlinarith [mul_pos h0 hA, mul_pos (sub_pos.2 h1) hW]
  constructor
  · intro h
    have := h (1 / 2) (by norm_num) (by norm_num)
    have hs := replicator_step hA hW (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpos : 0 < step rA rW (1 / 2) - 1 / 2 := by linarith
    rw [hs] at hpos
    have hd := hden (1 / 2) (by norm_num) (by norm_num)
    have := (div_pos_iff_of_pos_right hd).1 hpos
    nlinarith
  · intro hlt x h0 h1
    have hs := replicator_step hA hW h0.le h1.le
    have : 0 < x * (1 - x) * (rA - rW) / (x * rA + (1 - x) * rW) :=
      div_pos (mul_pos (mul_pos h0 (sub_pos.2 h1)) (sub_pos.2 hlt)) (hden x h0 h1)
    linarith

/-- **Displays in the window resist invasion by words alone**, and outside it they do not
(`d` in the window keeps `r_A > 0`). At the upper edge the two rates are equal; at `d = g` they
are equal only if `g = 0`. -/
theorem cred_resists_iff (hπ : 0 < p.π) (hβ : 0 < p.β) (hγ : 0 < p.γ) (hg : 0 ≤ p.g) {d : ℝ}
    (hd0 : 0 ≤ d) (hA : 0 < rateA p d) :
    (∀ x, 0 < x → x < 1 → x < step (rateA p d) (rateW p) x) ↔
      p.g < d ∧ d < 1 / p.γ - p.π / p.β := by
  rw [resists_invasion_iff hA (show 0 < rateW p from hπ), rateA_gt_iff p hπ hβ hγ hg hd0]

/-- Witness: `π = 1/4`, `β = 1/2`, `γ = 1/2`, `g = 1/10`: the upper edge `1/γ - π/β` is `3/2`, so
the window is `(1/10, 3/2)`; `d = 1` out-transmits `W`, and the adoption probability there is
`3/4 ≤ 1`. -/
theorem witness :
    1 / (⟨1/4, 1/2, 1/2, 1/10⟩ : Params).γ - (⟨1/4, 1/2, 1/2, 1/10⟩ : Params).π /
        (⟨1/4, 1/2, 1/2, 1/10⟩ : Params).β = 3 / 2 ∧
      rateW ⟨1/4, 1/2, 1/2, 1/10⟩ < rateA ⟨1/4, 1/2, 1/2, 1/10⟩ 1 ∧
      adoptA ⟨1/4, 1/2, 1/2, 1/10⟩ 1 = 3 / 4 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [rateA_gt_iff _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · unfold adoptA; norm_num

end

end Unification.Anthro.Ritual.CRED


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
