/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Unification.Anthro.Price
import Games.Core

set_option linter.unusedSectionVars false

/-!
# Three of the five rules for cooperation, each in its own exact model

Nowak (2006) states five conditions under which natural selection can favour cooperation in
the donation game, where a cooperator pays cost `c > 0` so that a partner receives benefit
`b > c`. This file proves the first three, each in a model in which the condition is exact
rather than approximate.

* Kin selection, `r > c/b` (`kin_favoured_iff`). Model: with probability `r` an individual's
  partner carries the same strategy (identity by descent); otherwise the partner is drawn from
  the population, where cooperators have frequency `x`. Cooperators earn strictly more than
  defectors at every frequency `x ∈ [0, 1]` iff `r b > c`.
* Direct reciprocity, `w > c/b` (`tft_ess_iff`). Model: a repeated donation game in which
  another round follows with probability `w`; tit-for-tat (cooperate first, then copy the
  partner's last move) against always-defect. Expected payoffs are computed from the moves the
  two memory-one strategies actually generate. Tit-for-tat is evolutionarily stable against
  always-defect iff `w > c/b`; always-defect is a strict Nash equilibrium against tit-for-tat
  for every `w` (`alld_strict`), so the two are alternative stable states only when `w > c/b`.
* Indirect reciprocity, `q > c/b` (`disc_stable_iff`). Model: each individual is donor once and
  recipient once per round with random partners; a discriminator helps any recipient except a
  defector whose reputation it knows, which it does with probability `q`; defectors never help.
  A population of discriminators resists invasion by rare defectors iff `q > c/b`.
  Assumption built into the payoffs: discriminators are always seen as good, so refusing a
  known defector never costs a discriminator help. That holds under standing-type norms and
  fails under image scoring (`IndirectReciprocity.imageScoring_punishes_justified_refusal`).

Players are individuals throughout.

## References
* M. A. Nowak, *Five rules for the evolution of cooperation*, Science 314 (2006), 1560–1563.
* W. D. Hamilton, *The genetical evolution of social behaviour I, II*, J. Theor. Biol. 7 (1964),
  1–16 and 17–52. The assortment form used here is a later textbook rendering of the rule.
* R. Axelrod & W. D. Hamilton, *The evolution of cooperation*, Science 211 (1981), 1390–1396.
* J. Maynard Smith, *The theory of games and the evolution of animal conflicts*, J. Theor. Biol.
  47 (1974), 209–221 (the two ESS conditions).
* M. A. Nowak & K. Sigmund, *Evolution of indirect reciprocity*, Nature 437 (2005), 1291–1298.
-/

namespace Unification.Signalling.GameTheory.CooperationRules

noncomputable section

/-! ### Kin selection -/

/-- DEFINITION. Expected payoff of a cooperator and of a defector when the partner shares the
focal strategy with probability `r` and is otherwise a random member of a population with
cooperator frequency `x`. -/
def kinC (b c r x : ℝ) : ℝ := b * (r + (1 - r) * x) - c
def kinD (b r x : ℝ) : ℝ := b * ((1 - r) * x)

/-- BRIDGE (Hamilton's rule, assortment form). Cooperators earn strictly more than defectors
at every population frequency iff `r b > c`, that is `r > c / b`.
Proof: the general lemma `Unification.Anthro.Price.hamilton_sign` in the upstream package `whole`. -/
theorem kin_favoured_iff {b c r : ℝ} (hb : 0 < b) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → kinD b r x < kinC b c r x) ↔ c / b < r := by
  have hpt : ∀ x : ℝ, kinD b r x < kinC b c r x ↔ c < r * b := fun x => by
    have h := Unification.Anthro.Price.hamilton_sign (W := 1) (V := 1)
      (Δ := kinC b c r x - kinD b r x) (r := r) (b := b) (c := c) one_pos one_pos
      (by unfold kinC kinD; ring)
    rwa [sub_pos] at h
  rw [div_lt_iff₀ hb]
  constructor
  · intro h
    exact (hpt 0).mp (h 0 le_rfl zero_le_one)
  · intro h x _ _
    exact (hpt x).mpr h

/-! ### Direct reciprocity -/

/-- A move in one round of the donation game. -/
inductive Move
  | C
  | D
  deriving DecidableEq

/-- DEFINITION. A memory-one strategy: a first move and a reply to the partner's last move. -/
structure MemOne where
  first : Move
  resp : Move → Move

/-- Tit-for-tat and always-defect. -/
def TFT : MemOne := ⟨.C, id⟩
def ALLD : MemOne := ⟨.D, fun _ => .D⟩

/-- The moves `(focal, partner)` in round `t`. -/
def play (σ τ : MemOne) : ℕ → Move × Move
  | 0 => (σ.first, τ.first)
  | t + 1 => (σ.resp (play σ τ t).2, τ.resp (play σ τ t).1)

/-- Focal payoff in one round: `b` if the partner cooperates, minus `c` if the focal cooperates. -/
def stage (b c : ℝ) (m : Move × Move) : ℝ :=
  (if m.2 = .C then b else 0) - (if m.1 = .C then c else 0)

/-- DEFINITION. Expected total payoff when round `t` is reached with probability `w ^ t`. -/
def V (b c w : ℝ) (σ τ : MemOne) : ℝ := ∑' t, w ^ t * stage b c (play σ τ t)

theorem play_TFT_TFT (t : ℕ) : play TFT TFT t = (.C, .C) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [play, ih]; rfl

/-- ILLUSTRATION (unpacks `play`). Always-defect's own move is `D` in every round. -/
theorem play_ALLD_fst (τ : MemOne) (t : ℕ) : (play ALLD τ t).1 = .D := by
  cases t <;> rfl

/-- ILLUSTRATION (unpacks `play`). Against always-defect the partner's move is `D` in every
round. -/
theorem play_ALLD_snd (σ : MemOne) (t : ℕ) : (play σ ALLD t).2 = .D := by
  cases t <;> rfl

theorem play_ALLD_TFT (t : ℕ) : play ALLD TFT (t + 1) = (.D, .D) := by
  show (ALLD.resp _, TFT.resp (play ALLD TFT t).1) = _
  rw [play_ALLD_fst]; rfl

theorem play_TFT_ALLD (t : ℕ) : play TFT ALLD (t + 1) = (.D, .D) := by
  show (TFT.resp (play TFT ALLD t).2, ALLD.resp _) = _
  rw [play_ALLD_snd]; rfl

/-- ILLUSTRATION (unpacks `play`). Two always-defectors play `(D, D)` in every round. -/
theorem play_ALLD_ALLD (t : ℕ) : play ALLD ALLD t = (.D, .D) := by
  cases t <;> rfl

/-- Only round `0` contributes when every later round gives `0`.
Proof: the general lemma `Games.Core.tsum_first` in the upstream package `whole`. -/
theorem tsum_first {w : ℝ} {f : ℕ → ℝ} (hf : ∀ t, f (t + 1) = 0) :
    ∑' t, w ^ t * f t = f 0 :=
  Games.Core.tsum_first hf

theorem V_TFT_TFT {b c w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    V b c w TFT TFT = (b - c) / (1 - w) := by
  unfold V
  simp only [play_TFT_TFT, stage, ↓reduceIte]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hw0 hw1]
  field_simp

theorem V_ALLD_TFT (b c w : ℝ) : V b c w ALLD TFT = b := by
  unfold V
  rw [tsum_first (fun t => by rw [play_ALLD_TFT]; simp [stage])]
  simp [play, stage, ALLD, TFT]

theorem V_TFT_ALLD (b c w : ℝ) : V b c w TFT ALLD = -c := by
  unfold V
  rw [tsum_first (fun t => by rw [play_TFT_ALLD]; simp [stage])]
  simp [play, stage, ALLD, TFT]

theorem V_ALLD_ALLD (b c w : ℝ) : V b c w ALLD ALLD = 0 := by
  unfold V
  simp [play_ALLD_ALLD, stage]

/-- DEFINITION. Maynard Smith's conditions for a strategy `I` to be evolutionarily stable
against a single mutant strategy `J`: `E(I,I) > E(J,I)`, or `E(I,I) = E(J,I)` and
`E(I,J) > E(J,J)`. -/
def IsESSAgainst (eII eIJ eJI eJJ : ℝ) : Prop := eJI < eII ∨ (eII = eJI ∧ eJJ < eIJ)

/-- BRIDGE (direct reciprocity). With `0 ≤ w < 1`, `0 < c` and `0 < b`, tit-for-tat is
evolutionarily stable against always-defect iff `w > c / b`. -/
theorem tft_ess_iff {b c w : ℝ} (hb : 0 < b) (hc : 0 < c) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    IsESSAgainst (V b c w TFT TFT) (V b c w TFT ALLD) (V b c w ALLD TFT) (V b c w ALLD ALLD)
      ↔ c / b < w := by
  rw [V_TFT_TFT hw0 hw1, V_TFT_ALLD, V_ALLD_TFT, V_ALLD_ALLD, div_lt_iff₀ hb]
  have h1w : 0 < 1 - w := by linarith
  unfold IsESSAgainst
  constructor
  · rintro (h | ⟨-, h⟩)
    · rw [lt_div_iff₀ h1w] at h; nlinarith
    · linarith
  · intro h
    left
    rw [lt_div_iff₀ h1w]; nlinarith

/-- BRIDGE. Always-defect is a strict Nash equilibrium against tit-for-tat for every `w`. -/
theorem alld_strict (b : ℝ) {c : ℝ} (hc : 0 < c) (w : ℝ) :
    V b c w TFT ALLD < V b c w ALLD ALLD := by
  rw [V_TFT_ALLD, V_ALLD_ALLD]; linarith

/-! ### Indirect reciprocity -/

/-- DEFINITION. Per-round expected payoffs when discriminators have frequency `x` and
defectors `1 - x`. A discriminator donor helps discriminators and helps a defector only when
it does not know the defector's reputation (probability `1 - q`). -/
def discPay (b c q x : ℝ) : ℝ := b * x - c * (x + (1 - x) * (1 - q))
def alldPay (b q x : ℝ) : ℝ := b * x * (1 - q)

/-- BRIDGE (indirect reciprocity). A population of discriminators (`x = 1`) does strictly
better than a rare defector iff `q > c / b`. -/
theorem disc_stable_iff {b c q : ℝ} (hb : 0 < b) :
    alldPay b q 1 < discPay b c q 1 ↔ c / b < q := by
  rw [div_lt_iff₀ hb]
  unfold alldPay discPay
  constructor <;> intro h <;> nlinarith

end

end Unification.Signalling.GameTheory.CooperationRules

#print axioms Unification.Signalling.GameTheory.CooperationRules.kin_favoured_iff
#print axioms Unification.Signalling.GameTheory.CooperationRules.V_TFT_TFT
#print axioms Unification.Signalling.GameTheory.CooperationRules.tft_ess_iff
#print axioms Unification.Signalling.GameTheory.CooperationRules.alld_strict
#print axioms Unification.Signalling.GameTheory.CooperationRules.disc_stable_iff
