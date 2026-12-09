/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.CrawfordSobel

/-!
# *Othello*: Iago as a Strategic Sender

**CONJECTURE (`othelloConjecture`):** Reading Act III, Scene 3 as a Crawford–Sobel cheap-talk
game (`Signalling.Games.CrawfordSobel`) in which Iago knows the state (`θ`, how far Cassio and
Desdemona are what they seem), Othello acts on what he is told (`y`), and Iago's interests
diverge sharply from Othello's (bias `b`). Iago announces the divergence to the audience in
the first scene (*"I am not what I am"*). Speech, hesitation and the planted handkerchief
(*"Trifles light as air / Are to the jealous confirmations strong"*) cost him nothing.

## What the formal model proves

1. **A sender as biased as Iago can convey nothing (`iago_bias_one_message`).** With bias
   `b ≥ 1/4` the only equilibrium pools every state into one message, whatever Iago says.
2. **Acting on a pooled report is costly (`acting_on_iago_is_costly`).** If Iago's messages
   carry no information, Othello's best action is the prior mean; any action that moves with
   the report does strictly worse in expected loss.
3. **Less biased witnesses could have told him more (`emilia_could_tell_three_things`,
   `othello_chose_the_least_informative_sender`).** A witness with bias `1/24` (Emilia,
   Desdemona, or Cassio, read as near-aligned with Othello) supports a three-message
   equilibrium, and in general a less biased sender never supports fewer messages than a more
   biased one.

## Where the formal reading stops

The model says what an equilibrium receiver would do: discount Iago completely. Othello does
not play the equilibrium. He misjudges Iago's bias (*"honest Iago"*), so the tragedy lies in
his belief about `b`, which the model takes as common knowledge. The model also leaves out
race and the Venetian court's use of a Moorish general, Desdemona's *"divided duty"*, Emilia's
final refusal to keep silent, and the unexplained malice that Coleridge called *"motive-hunting
of a motiveless malignity"*.
-/

namespace FortyTwo.Literature.Othello

noncomputable section

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.CrawfordSobel

/-- Epistemic tag: identifying Iago's insinuations with uniform-quadratic cheap talk is a
conjecture. -/
def othelloConjecture : ClaimStatus := .conjecture

/-- **Iago's bias leaves one message:** with bias `b ≥ 1/4`, `maxIntervals b = 1`, so every
partition equilibrium pools all states. -/
theorem iago_bias_one_message {b : ℝ} (hb : 1 / 4 ≤ b) : maxIntervals b = 1 := by
  have hb0 : 0 < b := by linarith
  have h1 := one_le_maxIntervals hb0
  by_contra hne
  have h2 : 2 ≤ maxIntervals b := by omega
  obtain ⟨_, ha⟩ := (partitionEq_exists_iff_le_max hb0 (by norm_num : 1 ≤ 2)).mpr h2
  have := partitionEq_condition (by norm_num : 1 ≤ 2) ha
  push_cast at this
  linarith

/-- **Acting on a pooled report is costly:** when Iago's messages pool, Othello faces the whole
prior `[0, 1]`; the action `1/2` uniquely minimises his integrated loss, so any action
`y ≠ 1/2` is strictly worse (`receiver_midpoint_optimal`). -/
theorem acting_on_iago_is_costly (y : ℝ) (hy : y ≠ 1 / 2) :
    ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) ^ 2 < ∫ θ in (0 : ℝ)..1, (y - θ) ^ 2 := by
  have h := (receiver_midpoint_optimal (l := 0) (r := 1) one_pos y).2
  have e : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [e] at h
  exact h hy

/-- **A near-aligned witness can tell three things apart:** with bias `1/24` a three-interval
partition equilibrium exists (`partitionEq_exists_iff`: `2·3·2·(1/24) = 1/2 < 1`). -/
theorem emilia_could_tell_three_things : ∃ a, IsPartitionEq (1 / 24) 3 a := by
  rw [partitionEq_exists_iff (by norm_num) (by norm_num)]
  norm_num

/-- **Othello chose the least informative sender:** a less biased witness never supports fewer
messages than Iago (`maxIntervals_antitone`); with Iago at `b ≥ 1/4` and a witness at `1/24`,
Iago supports one message and the witness at least three. -/
theorem othello_chose_the_least_informative_sender {bIago : ℝ} (hI : 1 / 4 ≤ bIago) :
    maxIntervals bIago ≤ maxIntervals (1 / 24) ∧
      maxIntervals bIago = 1 ∧ 3 ≤ maxIntervals (1 / 24) := by
  refine ⟨maxIntervals_antitone (by norm_num) (by linarith), iago_bias_one_message hI, ?_⟩
  exact (partitionEq_exists_iff_le_max (by norm_num) (by norm_num)).mp
    emilia_could_tell_three_things

end

end FortyTwo.Literature.Othello
