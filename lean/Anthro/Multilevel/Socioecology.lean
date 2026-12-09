/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Foraging.IdealFree
import Anthro.Codes.Landau

/-!
# The socioecological model: contest, scramble, dispersal and dominance style

The hypothesis (van Schaik; Wrangham; Isbell; Sterck, Watts & van Schaik 1997; sources in
`docs/MULTILEVEL.md`): the distribution of food sets the kind of competition among females,
and competition sets female dispersal and the style of dominance relationships. Clumped,
usurpable food in patches smaller than the group produces within-group contest (WGC) and
despotic, nepotistic relationships among philopatric female kin; dispersed or large patches
produce scramble and egalitarian relationships; defendable resources produce between-group
contest (BGC), which favours female philopatry and within-group tolerance. Every actor is an
individual person, a woman; the group is the set of women, not an agent. The model comes from
studies of non-human primates; whether its premises hold for any human society is THESIS.
individual female; the group is the set of females, not an agent.

## Model (DEFINITION, a stated model)

A group of `n > 0` females feeds at a patch with `s ≥ 0` feeding sites of quality `q > 0`.
If `n ≤ s` everyone feeds; if `s < n` only `s` can. Under scramble each female's expected
intake is `q · min(s, n) / n`; a top-ranked female who wins contests always feeds, so her
gain over the scramble share is `contestGain q s n = q · max 0 (1 - s/n)`. Fighting costs `κ`.

* `contestGain_pos_iff` (PROVED): a rank advantage exists iff the patch is smaller than the
  group, `s < n`.
* `wgc_strong_iff` (PROVED): for `0 ≤ κ`, contest pays (`κ < contestGain`) iff
  `s < n (1 - κ/q)`: the classification threshold on patch size relative to group size.
* `contestGain_antitone_patch`, `contestGain_mono_group` (PROVED): WGC weakens with patch size
  and strengthens with group size.
* `scramble_equal_intake` (BRIDGE to `Anthro.Foraging.IdealFree`): when females distribute
  over patches in the ideal free way, every female's intake is total food over group size,
  so no rank effect exists without within-patch contest.
* BGC: a defendable resource of value `QB` with defendability `δ ∈ [0,1]` is shared among the
  `n` group members; participating costs `κB`. `bgc_strong_iff` (PROVED): BGC pays iff
  `n κB < δ QB`.

## Dispersal and dominance style

* `philopatry_favoured_iff` (PROVED, under the NAMED PREMISE that a philopatric female's
  benefit is kin support worth `r (contestGain + bgcGain)` against a dispersal benefit `D`):
  with no BGC, philopatry is favoured iff `s < n (1 - D / (r q))`.
* `despotic_landau_one` (BRIDGE to `Anthro.Codes.Landau.Tournament.landau_eq_one_iff`): if
  contests are settled by a fixed ranking of fighting ability (the despotic case), the
  dominance tournament is transitive and Landau's linearity index `h` equals `1`.
* `sterck_class_by_patch` (PROVED, with the classification rule as NAMED PREMISE): with the
  four Sterck et al. (1997) categories assigned from (WGC strong?, BGC strong?), lowering patch
  size below `n (1 - κ/q)` moves a group into the resident-nepotistic categories.

Whether any population follows these thresholds is THESIS; the comparative predictions are in
Whether wild primates follow these thresholds is THESIS; the comparative predictions are in
`docs/MULTILEVEL.md`.
-/

namespace Anthro.Multilevel.Socioecology

noncomputable section

/-! ## Within-group contest -/

/-- DEFINITION. The top-ranked female's gain over the scramble share on a patch of `s` sites in a
group of `n`. -/
def contestGain (q s n : ℝ) : ℝ := q * max 0 (1 - s / n)

/-- PROVED (identity). The scramble share `q min(s,n)/n` is `q` minus the contest gain. -/
theorem scramble_share_eq {q s n : ℝ} (hn : 0 < n) :
    q * min s n / n = q - contestGain q s n := by
  unfold contestGain
  rcases le_total s n with h | h
  · rw [min_eq_left h, max_eq_right (by rw [sub_nonneg, div_le_one hn]; exact h)]
    ring
  · rw [min_eq_right h, max_eq_left (by rw [sub_nonpos, le_div_iff₀ hn]; linarith),
      mul_zero, sub_zero, mul_div_assoc, div_self hn.ne', mul_one]

/-- PROVED. A rank advantage exists iff the patch is smaller than the group. -/
theorem contestGain_pos_iff {q s n : ℝ} (hq : 0 < q) (hn : 0 < n) :
    0 < contestGain q s n ↔ s < n := by
  unfold contestGain
  rw [mul_pos_iff_of_pos_left hq, lt_max_iff]
  simp only [lt_irrefl, false_or, sub_pos, div_lt_one hn]

/-- PROVED. **WGC threshold.** For fighting cost `κ ≥ 0`, contest pays iff
`s < n (1 - κ/q)`. -/
theorem wgc_strong_iff {q s n κ : ℝ} (hq : 0 < q) (hn : 0 < n) (hκ : 0 ≤ κ) :
    κ < contestGain q s n ↔ s < n * (1 - κ / q) := by
  unfold contestGain
  rw [← div_lt_iff₀' hq, lt_max_iff]
  have hκq : 0 ≤ κ / q := div_nonneg hκ hq.le
  constructor
  · rintro (h | h)
    · linarith
    · have : s / n < 1 - κ / q := by linarith
      rwa [div_lt_iff₀ hn, mul_comm] at this
  · intro h
    right
    have : s / n < 1 - κ / q := by rwa [div_lt_iff₀ hn, mul_comm]
    linarith

/-- PROVED. WGC weakens as patches grow. -/
theorem contestGain_antitone_patch {q n : ℝ} (hq : 0 ≤ q) (hn : 0 < n) :
    Antitone fun s => contestGain q s n := by
  intro s s' hss
  unfold contestGain
  apply mul_le_mul_of_nonneg_left _ hq
  apply max_le_max le_rfl
  have := div_le_div_of_nonneg_right hss hn.le
  linarith

/-- PROVED. WGC strengthens as the group grows (for `s ≥ 0`). -/
theorem contestGain_mono_group {q s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) {n n' : ℝ} (hn : 0 < n)
    (hnn : n ≤ n') : contestGain q s n ≤ contestGain q s n' := by
  unfold contestGain
  apply mul_le_mul_of_nonneg_left _ hq
  apply max_le_max le_rfl
  have := div_le_div_of_nonneg_left hs hn hnn
  linarith

/-- BRIDGE (`Anthro.Foraging.IdealFree.inputMatching_equal_intake`). Under the ideal free
distribution of `N` females over patches of food `Q i`, every female's intake is
`(∑ Q) / N`, whichever patch she is in. -/
theorem scramble_equal_intake {ι : Type*} [Fintype ι] [Nonempty ι] {Q : ι → ℝ}
    (hQ : ∀ i, 0 < Q i) {N : ℝ} (hN : 0 < N) (i j : ι) :
    Anthro.Foraging.IdealFree.intake Q (Anthro.Foraging.IdealFree.inputMatching Q N) i =
      Anthro.Foraging.IdealFree.intake Q (Anthro.Foraging.IdealFree.inputMatching Q N) j := by
  rw [Anthro.Foraging.IdealFree.inputMatching_equal_intake hQ hN,
    Anthro.Foraging.IdealFree.inputMatching_equal_intake hQ hN]

/-! ## Between-group contest -/

/-- DEFINITION. Per-member gain from winning a defendable resource `QB` of defendability `δ`. -/
def bgcGain (δ QB n : ℝ) : ℝ := δ * QB / n

/-- PROVED. **BGC threshold.** Participation (cost `κB`) pays iff `n κB < δ QB`. -/
theorem bgc_strong_iff {δ QB n κB : ℝ} (hn : 0 < n) :
    κB < bgcGain δ QB n ↔ n * κB < δ * QB := by
  unfold bgcGain
  rw [lt_div_iff₀ hn, mul_comm]

/-! ## Dispersal and dominance style -/

/-- DEFINITION (NAMED PREMISE in the docs). A philopatric female's net advantage: kin support
of relatedness `r` in within- and between-group contests, against a dispersal benefit `D`. -/
def philopatryAdvantage (r q s n δ QB D : ℝ) : ℝ :=
  r * (contestGain q s n + bgcGain δ QB n) - D

/-- PROVED. With no between-group contest (`δ = 0`), philopatry is favoured iff
`s < n (1 - D / (r q))`. -/
theorem philopatry_favoured_iff {r q s n QB D : ℝ} (hr : 0 < r) (hq : 0 < q) (hn : 0 < n)
    (hD : 0 ≤ D) :
    0 < philopatryAdvantage r q s n 0 QB D ↔ s < n * (1 - D / (r * q)) := by
  unfold philopatryAdvantage bgcGain
  simp only [zero_mul, zero_div, add_zero, sub_pos]
  have hDr : 0 ≤ D / r := div_nonneg hD hr.le
  rw [← div_lt_iff₀' hr, wgc_strong_iff hq hn hDr, div_div]

/-- DEFINITION. The dominance tournament when contests are settled by fighting ability `a`
(the despotic case): `i` beats `j` iff `a j < a i`. -/
def abilityTournament {n : ℕ} (a : Fin n → ℝ) (ha : Function.Injective a) :
    Anthro.Codes.Landau.Tournament n where
  beats i j := decide (a j < a i)
  irrefl i := by simp
  asymm i j h := by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at h ⊢
    exact h.le
  total i j hij := by
    simp only [decide_eq_true_eq]
    rcases lt_or_gt_of_ne (ha.ne hij) with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- BRIDGE (`Anthro.Codes.Landau.Tournament.landau_eq_one_iff`). A despotic group whose contests
follow a fixed ranking of fighting ability has a perfectly linear hierarchy: Landau's `h = 1`. -/
theorem despotic_landau_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : Function.Injective a) :
    Anthro.Codes.Landau.landau n (abilityTournament a ha).score = 1 := by
  rw [Anthro.Codes.Landau.Tournament.landau_eq_one_iff _ hn]
  intro i j k hij hjk
  simp only [abilityTournament, decide_eq_true_eq] at hij hjk ⊢
  exact hjk.trans hij

/-- DEFINITION. The four categories of Sterck, Watts & van Schaik (1997). -/
inductive SterckClass
  | dispersalEgalitarian
  | residentEgalitarian
  | residentNepotistic
  | residentNepotisticTolerant
  deriving DecidableEq

open Classical in
/-- DEFINITION (NAMED PREMISE: the classification rule). Strong WGC gives a nepotistic class,
strong BGC a resident (and, with WGC, tolerant) class, neither gives dispersal-egalitarian. -/
def classify (wgc bgc : Prop) : SterckClass :=
  if wgc then (if bgc then .residentNepotisticTolerant else .residentNepotistic)
  else (if bgc then .residentEgalitarian else .dispersalEgalitarian)

/-- DEFINITION. The class of a group, from the stated contest model. -/
def groupClass (q s n κ δ QB κB : ℝ) : SterckClass :=
  classify (κ < contestGain q s n) (κB < bgcGain δ QB n)

/-- PROVED. **Classification by patch size.** With fighting cost `κ ≥ 0`, a group is in a
resident-nepotistic class iff its patches are smaller than `n (1 - κ/q)`. -/
theorem sterck_class_by_patch {q s n κ δ QB κB : ℝ} (hq : 0 < q) (hn : 0 < n) (hκ : 0 ≤ κ) :
    (groupClass q s n κ δ QB κB = .residentNepotistic ∨
      groupClass q s n κ δ QB κB = .residentNepotisticTolerant) ↔ s < n * (1 - κ / q) := by
  rw [← wgc_strong_iff hq hn hκ]
  unfold groupClass classify
  by_cases hw : κ < contestGain q s n <;> by_cases hb : κB < bgcGain δ QB n <;> simp [hw, hb]

end

end Anthro.Multilevel.Socioecology
