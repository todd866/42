/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Signalling.Games.CrawfordSobel
import Anthro.Property.Inheritance

/-!
# *King Lear*: the Love Test as Cheap Talk

**CONJECTURE (`kingLearConjecture`):** Reading the love test of Act I, Scene 1 (*"Which of you
shall we say doth love us most, / That we our largest bounty may extend"*) as a
Crawford–Sobel cheap-talk game (`Signalling.Games.CrawfordSobel`). Each daughter knows how
much she loves her father (the state `θ`); Lear sets her share of the kingdom (the action
`y`); a daughter gains when her share runs above what her love warrants (bias `b > 0`); and
speech is free and unverifiable. The play does not give a number for `b`; the reading
supposes that a third of a kingdom makes it large.

## What the formal model proves

1. **A large bounty leaves only babbling (`love_test_babbles`, `love_test_one_message`).**
   If the bias is at least `1/4`, no partition equilibrium with two or more intervals exists:
   every equilibrium of the love test pools all daughters into one message, so Goneril's
   *"more than word can wield the matter"* and Regan's echo carry no information about love.
2. **Lear should ignore the speeches (`lear_best_reply_ignores_speech`).** When the
   speeches pool, Lear's loss-minimising division is the prior mean, and any division that
   moves with the speeches does strictly worse.
3. **Raising the stakes lowers what can be said (`larger_bounty_fewer_messages`).** A larger
   bias never permits more distinguishable messages. By offering *"our largest bounty"* Lear
   destroys the information he asks for.
4. **A modest stake would have let love speak (`small_stake_two_messages`).** For bias
   below `1/4` a two-message equilibrium exists, so Cordelia's bounded *"according to my
   bond; no more nor less"* could have been heard as information.

## Where the formal reading stops

5. **Division creates nothing (`lear_division_creates_nothing`).** Splitting the kingdom
   into `k` equal shares (`Anthro.Property.Inheritance`) leaves the total unchanged and gives
   each heir `1/k` of it: the bidding in Act I decides only who holds which part.
6. **Edmund is the landless son (`edmund_is_the_landless_son`).** Under primogeniture with two
   sons, one estate passes intact and exactly one son is left without land, the
   position Edmund names in Act I, Scene 2: *"Legitimate Edgar, I must have your land."*

## Where the formal reading stops

The model has one sender, a uniform prior and quadratic losses; the play has three daughters
bidding against each other, a father who wants flattery as much as information, and a
daughter (Cordelia) who refuses to play rather than sending the pooled message. The
inheritance model counts estates and their sizes; it does not model Lear's real error in
dividing before death, which is that he gives away the leverage that secured his own keep
(the Fool's *"thou hadst little wit in thy bald crown when thou gav'st thy golden one away"*).
That premise, and the reading of Edmund's bastardy as exclusion by an inheritance rule rather
than by birth order, are stated here in prose and not proved.
-/

namespace FortyTwo.Literature.KingLear

noncomputable section

open FortyTwo.Primitives
open Unification.Signalling.GameTheory.CrawfordSobel
open Unification.Anthro.Property.Inheritance

/-- Epistemic tag: identifying the love test with uniform-quadratic cheap talk is a
conjecture. -/
def kingLearConjecture : ClaimStatus := .conjecture

/-- **The love test babbles under a large bounty:** with bias `b ≥ 1/4`, no partition
equilibrium with `N ≥ 2` intervals exists (`partitionEq_exists_iff`). -/
theorem love_test_babbles {b : ℝ} (hb : 1 / 4 ≤ b) {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ a, IsPartitionEq b N a := by
  have hb0 : 0 < b := by linarith
  rw [partitionEq_exists_iff hb0 (by omega : 1 ≤ N), not_lt]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (4 : ℝ) ≤ 2 * N * (N - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hb0.le]

/-- **Only one message survives:** with bias `b ≥ 1/4`, the Crawford–Sobel bound
`maxIntervals b` equals `1`. -/
theorem love_test_one_message {b : ℝ} (hb : 1 / 4 ≤ b) : maxIntervals b = 1 := by
  have hb0 : 0 < b := by linarith
  have h1 := one_le_maxIntervals hb0
  by_contra hne
  have h2 : 2 ≤ maxIntervals b := by omega
  exact love_test_babbles hb le_rfl ((partitionEq_exists_iff_le_max hb0 (by norm_num)).mpr h2)

/-- **Lear's best reply ignores pooled speeches:** when every daughter sends the same
message, Lear faces the whole prior `[0, 1]`; the division `1/2` uniquely minimises his
integrated loss (`receiver_midpoint_optimal`). -/
theorem lear_best_reply_ignores_speech (y : ℝ) (hy : y ≠ 1 / 2) :
    ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) ^ 2 < ∫ θ in (0 : ℝ)..1, (y - θ) ^ 2 := by
  have h := (receiver_midpoint_optimal (l := 0) (r := 1) one_pos y).2
  have e : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [e] at h
  exact h hy

/-- **A larger bounty never buys more information:** if the bias rises from `b` to `b'`, the
number of distinguishable messages does not rise (`maxIntervals_antitone`). -/
theorem larger_bounty_fewer_messages {b b' : ℝ} (hb : 0 < b) (hbb' : b ≤ b') :
    maxIntervals b' ≤ maxIntervals b :=
  maxIntervals_antitone hb hbb'

/-- **A modest stake lets love speak:** with bias `0 < b < 1/4`, a two-message partition
equilibrium exists. -/
theorem small_stake_two_messages {b : ℝ} (hb : 0 < b) (hb4 : b < 1 / 4) :
    ∃ a, IsPartitionEq b 2 a := by
  rw [partitionEq_exists_iff hb (by norm_num)]
  push_cast
  linarith

/-- **Division creates nothing:** splitting an estate `W₀` once among `k ≥ 1` heirs gives `k`
shares of `W₀ / k` each (with no growth, `g = 1`), and the shares sum to `W₀` (`total_equal`). -/
theorem lear_division_creates_nothing (W₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    partibleCount k 1 = k ∧ partibleSize W₀ 1 k 1 = W₀ / k ∧
      (partibleCount k 1 : ℝ) * partibleSize W₀ 1 k 1 = W₀ := by
  have ht := (total_equal W₀ 1 k hk 1).1
  refine ⟨by simp [partible_count], by rw [partible_size]; ring, ?_⟩
  simpa using ht

/-- **Edmund is the landless son:** with two sons and one generation of primogeniture, one
estate passes and exactly one son is left without land (`primo_landless`). -/
theorem edmund_is_the_landless_son : partibleCount 2 1 - primoCount 1 = 1 :=
  by simpa using (primo_landless (k := 2) (by norm_num) 1).1

/-- **The love test in one statement:** under a large bounty (`b ≥ 1/4`) the test pools every
daughter into a single message and Lear's best division ignores what is said; under a modest
stake (`b < 1/4`) a two-message equilibrium exists. -/
theorem love_test_summary {b : ℝ} (hb : 1 / 4 ≤ b) {c : ℝ} (hc : 0 < c) (hc4 : c < 1 / 4) :
    maxIntervals b = 1 ∧
      (∀ y : ℝ, y ≠ 1 / 2 →
        ∫ θ in (0 : ℝ)..1, (1 / 2 - θ) ^ 2 < ∫ θ in (0 : ℝ)..1, (y - θ) ^ 2) ∧
      (∃ a, IsPartitionEq c 2 a) :=
  ⟨love_test_one_message hb, lear_best_reply_ignores_speech, small_stake_two_messages hc hc4⟩

end

end FortyTwo.Literature.KingLear
