/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Reputation

/-!
# A written constitution with deposal: constraining an elected captain

A stylised version of the argument in Leeson (2007), "An-arrgh-chy: the law and economics of
pirate organization", *Journal of Political Economy* 115 [verify]. No court stands over the crew.
The crew elects a captain, who has the power to allocate the take. Every actor is a person.

* The captain draws `w` per period, an ordinary crew member `s`. By abusing his power the captain
  can take `G` more per period from the crew's shares (DEFINITION).
* Under a written constitution, abuse is found out with probability `d`; if the crew then votes,
  a majority deposes him and he serves on as an ordinary hand (`s` per period) (DEFINITION).
  Each crew member bears a voting cost `κ` (time, risk of reprisal), and the `n` crew members
  share the loss `G` equally.

Results, on the shared keep-or-break engine `FortyTwo.Law.Enforcement.Reputation`:

* `captain_keeps_iff` (PROVED): with deposal probability `q`, abuse is unprofitable over every plan
  iff `(1 - δ)·G ≤ δ·q·(w - s)`: the gain per period is no more than the expected loss of office,
  the deposal probability times the discounted premium of office.
* `no_check_abuse_pays` (PROVED): with no check (`q = 0`) abuse pays for every `G > 0`.
* `no_premium_no_discipline` (PROVED): if office carries no premium (`w ≤ s`) deposal deters
  nothing.
* `vote_credible_iff` (PROVED): each crew member votes to depose iff
  `κ·(1 - δ)·n ≤ δ·G` (NAMED PREMISE: each voter treats his vote as decisive; free-riding and the
  majority rule are not modelled).
* `constitution_band` (PROVED): with voting costs, the constitution restrains the captain iff
  `G ≤ 0` or `κ(1 - δ)n ≤ δG` and `(1 - δ)G ≤ δd(w - s)`. Abuse too petty to be worth a vote
  goes unchecked; abuse too large for the office premium goes unchecked; the constitution works
  in the band between.
* `restraint_needs_check_and_premium` (PROVED): if abuse gains anything (`G > 0`) and the captain
  nonetheless keeps faith, then the deposal probability is positive and office carries a premium:
  both the check and the stake in office are necessary.

Reading (THESIS): where formal law is absent, persons who must cooperate will write their own
checks on the powers they delegate, and those checks work only within a band fixed by the
premium of office, the chance abuse is detected, and the cost of acting on it.
-/

namespace FortyTwo.Law.Enforcement.Constitution

open FortyTwo.Law.Enforcement.Reputation

/-- **DEFINITION. The captain's problem.** Keeping faith pays `w` and continues with weight `δ`.
Abusing pays `w + G` now; with probability `q` he is deposed and receives `s` per period from
the next period on (present value `δ·q·s/(1 - δ)`), and with probability `1 - q` he faces the same
choice again (continuation weight `δ(1 - q)`). -/
noncomputable def captain (w s G δ q : ℝ) : Problem :=
  ⟨w, δ, w + G + δ * q * s / (1 - δ), δ * (1 - q)⟩

/-- **PROVED.** Helper: the captain's problem satisfies the engine's standing assumptions. -/
lemma captain_valid {w s G δ q : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : (captain w s G δ q).Valid :=
  ⟨hw, hδ0, hδ1, mul_nonneg hδ0 (by linarith),
    lt_of_le_of_lt (mul_le_of_le_one_right hδ0 (by linarith)) hδ1⟩

/-- **PROVED. Abuse of office is unprofitable iff the expected loss of office covers the gain.**
Over every plan, keeping faith is optimal iff `(1 - δ)·G ≤ δ·q·(w - s)`, i.e.
`G ≤ q · δ(w - s)/(1 - δ)`. -/
theorem captain_keeps_iff {w s G δ q : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (∀ plan, (captain w s G δ q).value plan ≤ (captain w s G δ q).value Problem.keepAlways) ↔
      (1 - δ) * G ≤ δ * q * (w - s) := by
  rw [Problem.keep_optimal_iff (captain_valid hw hδ0 hδ1 hq0 hq1)]
  show w + G + δ * q * s / (1 - δ) ≤ (1 - δ * (1 - q)) * (w / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  have e1 : δ * q * s / (1 - δ) = (δ * q * s) / (1 - δ) := rfl
  have e2 : (1 - δ * (1 - q)) * (w / (1 - δ)) = w + δ * q * w / (1 - δ) := by
    field_simp; ring
  rw [e2, e1]
  constructor
  · intro h
    have : G ≤ δ * q * w / (1 - δ) - δ * q * s / (1 - δ) := by linarith
    rw [← sub_div, le_div_iff₀ h1] at this
    linarith
  · intro h
    have : G ≤ δ * q * w / (1 - δ) - δ * q * s / (1 - δ) := by
      rw [← sub_div, le_div_iff₀ h1]; linarith
    linarith

/-- **PROVED. Without a check, abuse pays.** With `q = 0`, abuse beats faithfulness for every
`G > 0`. -/
theorem no_check_abuse_pays {w s G δ : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hG : 0 < G) :
    ¬ ∀ plan, (captain w s G δ 0).value plan ≤ (captain w s G δ 0).value Problem.keepAlways := by
  rw [captain_keeps_iff hw hδ0 hδ1 le_rfl zero_le_one]
  have : 0 < (1 - δ) * G := mul_pos (by linarith) hG
  simp only [mul_zero, zero_mul, not_le]
  exact this

/-- **PROVED. No premium, no discipline.** If office pays no more than an ordinary share
(`w ≤ s`), abuse pays for every `G > 0` whatever the deposal probability. -/
theorem no_premium_no_discipline {w s G δ q : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hws : w ≤ s) (hG : 0 < G) :
    ¬ ∀ plan, (captain w s G δ q).value plan ≤ (captain w s G δ q).value Problem.keepAlways := by
  rw [captain_keeps_iff hw hδ0 hδ1 hq0 hq1, not_le]
  have h1 : δ * q * (w - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0 hq0) (by linarith)
  have h2 : 0 < (1 - δ) * G := mul_pos (by linarith) hG
  linarith

/-- **DEFINITION. A credible vote.** A crew member bears cost `κ` to vote. Deposal ends the
abuse from the next period, saving him `δ·(G/n)/(1 - δ)`. He votes iff that saving covers `κ`.
NAMED PREMISE (pivotality): each hand counts the whole saving as the return to his own vote, as
if it were decisive; free-riding among voters and the majority rule itself are not modelled. -/
def VoteCredible (n κ δ G : ℝ) : Prop := κ ≤ δ * (G / n) / (1 - δ)

/-- **PROVED. When the crew votes.** With `n > 0` crew members, the vote is credible iff
`κ·(1 - δ)·n ≤ δ·G`. -/
theorem vote_credible_iff {n κ δ G : ℝ} (hn : 0 < n) (hδ1 : δ < 1) :
    VoteCredible n κ δ G ↔ κ * (1 - δ) * n ≤ δ * G := by
  unfold VoteCredible
  have h1 : 0 < 1 - δ := by linarith
  rw [le_div_iff₀ h1, mul_div_assoc', le_div_iff₀ hn]

open Classical in
/-- **DEFINITION. Deposal probability under the constitution.** Abuse is found out with
probability `d`; the crew deposes if its vote is credible (symmetric crew: if one votes, a
majority votes). -/
noncomputable def deposal (d n κ δ G : ℝ) : ℝ := if VoteCredible n κ δ G then d else 0

/-- **PROVED. The constitutional band.** With detection probability `d ∈ [0, 1]`, `n > 0` crew
voting cost `κ` and an office premium `w - s ≥ 0`, the captain keeps faith over every plan iff
`G ≤ 0`, or the vote is credible (`κ(1 - δ)n ≤ δG`) and `(1 - δ)G ≤ δ·d·(w - s)`. -/
theorem constitution_band {w s G δ d n κ : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hn : 0 < n) (hws : s ≤ w) :
    (∀ plan, (captain w s G δ (deposal d n κ δ G)).value plan ≤
        (captain w s G δ (deposal d n κ δ G)).value Problem.keepAlways) ↔
      G ≤ 0 ∨ (κ * (1 - δ) * n ≤ δ * G ∧ (1 - δ) * G ≤ δ * d * (w - s)) := by
  have h1 : 0 < 1 - δ := by linarith
  unfold deposal
  split_ifs with hv
  · rw [captain_keeps_iff hw hδ0 hδ1 hd0 hd1, ← vote_credible_iff hn hδ1]
    constructor
    · intro h; exact Or.inr ⟨hv, h⟩
    · rintro (h | ⟨_, h⟩)
      · have : (1 - δ) * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le h
        have : 0 ≤ δ * d * (w - s) := mul_nonneg (mul_nonneg hδ0 hd0) (by linarith)
        linarith
      · exact h
  · rw [captain_keeps_iff hw hδ0 hδ1 le_rfl zero_le_one, ← vote_credible_iff hn hδ1]
    simp only [mul_zero, zero_mul]
    constructor
    · intro h; left; exact le_of_mul_le_mul_left (by linarith) h1
    · rintro (h | ⟨h, _⟩)
      · exact mul_nonpos_of_nonneg_of_nonpos h1.le h
      · exact absurd h hv

/-- **PROVED. Restraint needs both a check and a premium.** If `G > 0` and keeping faith is
optimal over every plan, then `0 < q` and `s < w`. -/
theorem restraint_needs_check_and_premium {w s G δ q : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hG : 0 < G)
    (h : ∀ plan, (captain w s G δ q).value plan ≤ (captain w s G δ q).value Problem.keepAlways) :
    0 < q ∧ s < w := by
  rw [captain_keeps_iff hw hδ0 hδ1 hq0 hq1] at h
  have hpos : 0 < δ * q * (w - s) := lt_of_lt_of_le (mul_pos (by linarith) hG) h
  refine ⟨?_, ?_⟩
  · by_contra hq; rw [not_lt] at hq
    have : q = 0 := le_antisymm hq hq0
    rw [this] at hpos; simp at hpos
  · by_contra hs; rw [not_lt] at hs
    have : δ * q * (w - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ0 hq0) (by linarith)
    linarith

end FortyTwo.Law.Enforcement.Constitution
