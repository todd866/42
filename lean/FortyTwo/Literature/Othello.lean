/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.CrawfordSobel

/-!
# *Othello*: Iago as a Strategic Sender

**THESIS (`othelloConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading Act III, Scene 3 as a Crawford–Sobel cheap-talk
game (`Signalling.Games.CrawfordSobel`) in which Iago knows the state (`θ`, how far Cassio and
Desdemona are what they seem), Othello acts on what he is told (`y`), and Iago's interests
diverge sharply from Othello's (bias `b`). Iago announces the divergence to the audience in
the first scene (*"I am not what I am"*). Speech, hesitation and the planted handkerchief
(*"Trifles light as air / Are to the jealous confirmations strong"*) cost him nothing.

## What the formal model proves

1. **At bias `b ≥ 1/4` only one interval is possible (`iago_bias_one_message`).** BRIDGE
   (Crawford and Sobel 1982, uniform-quadratic case): `maxIntervals b = 1`. That Iago, read as
   this sender, conveys nothing is THESIS.
2. **Prior loss (`othello_prior_loss_minimised_at_half`).** PROVED (cf.
   `receiver_midpoint_optimal`): against the whole prior `[0, 1]` the action `1/2` uniquely
   minimises the integrated loss. No message appears in the statement; that acting on a pooled
   report is costly is THESIS.
3. **A less biased sender supports at least as many intervals
   (`othello_chose_the_least_informative_sender`).** PROVED (cf. `maxIntervals_antitone`). That
   Othello "chose" the least informative sender is THESIS. `emilia_could_tell_three_things` is
   an ILLUSTRATION: a hand-set bias `1/24` (standing for Emilia, Desdemona or Cassio, read as
   near-aligned with Othello) for which a three-interval equilibrium exists.

## Where the formal reading stops

The model says what an equilibrium receiver would do: discount Iago completely. Othello does
not play the equilibrium. He misjudges Iago's bias (*"honest Iago"*), so the tragedy lies in
his belief about `b`, which the model takes as common knowledge. The model also leaves out
race and the Duke and senators' reliance on a Moorish general, Desdemona's *"divided duty"*,
Emilia's final refusal to keep silent, and Iago's malice, for which he offers several motives
and settles on none.
-/

namespace FortyTwo.Literature.Othello

noncomputable section

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.CrawfordSobel

/-- Epistemic tag: identifying Iago's insinuations with uniform-quadratic cheap talk is a
conjecture. -/
def othelloConjecture : ClaimStatus := .conjecture

/-- BRIDGE (Crawford and Sobel 1982, uniform-quadratic case). With bias `b ≥ 1/4`,
`maxIntervals b = 1`, so every partition equilibrium pools all states. -/
theorem iago_bias_one_message {b : ℝ} (hb : 1 / 4 ≤ b) : maxIntervals b = 1 := by
  have hb0 : 0 < b := by linarith
  have h1 := one_le_maxIntervals hb0
  by_contra hne
  have h2 : 2 ≤ maxIntervals b := by omega
  obtain ⟨_, ha⟩ := (partitionEq_exists_iff_le_max hb0 (by norm_num : 1 ≤ 2)).mpr h2
  have := partitionEq_condition (by norm_num : 1 ≤ 2) ha
  push_cast at this
  linarith

/-- PROVED (cf. `receiver_midpoint_optimal`). **Prior loss:** against the whole prior `[0, 1]`
the action `1/2` uniquely minimises the integrated loss, so any `y ≠ 1/2` is strictly worse. No
message appears in the statement; applying it to Iago's pooled report is a reading (THESIS). -/
theorem othello_prior_loss_minimised_at_half (y : ℝ) (hy : y ≠ 1 / 2) :
    ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) ^ 2 < ∫ θ in (0 : ℝ)..1, (y - θ) ^ 2 := by
  have h := (receiver_midpoint_optimal (l := 0) (r := 1) one_pos y).2
  have e : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [e] at h
  exact h hy

/-- ILLUSTRATION (a hand-set bias). With bias `1/24` a three-interval partition equilibrium
exists (`partitionEq_exists_iff`: `2·3·2·(1/24) = 1/2 < 1`). -/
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
