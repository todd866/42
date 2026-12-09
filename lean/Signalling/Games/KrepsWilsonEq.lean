/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.KrepsWilson
import Mathlib.Tactic.LinearCombination

set_option linter.unusedSectionVars false

/-!
# The Kreps–Wilson equilibrium of the finite chain store

The game of `KrepsWilson`: prior `μ` on a tough incumbent that always fights; the normal
incumbent gets `a > 1` when an entrant stays out, `0` if it accommodates and `−1` if it fights; an
entrant gets `0` out, `b` accommodated, `b − 1` fought, `0 < b < 1`. The state is `(k, p)`: `k`
rounds left including the current one, `p` the public belief that the incumbent is tough.

**The profile.**
* Entrant (`εs`): enters for sure if `p < b^k`, with probability `1 − 1/a` if `p = b^k`, stays out
  if `p > b^k`.
* Normal incumbent after entry (`βs`): accommodates in the last round; with `k ≥ 2` it fights for
  sure if `p ≥ b^(k−1)` and otherwise fights with probability `β(p, b^(k−1))`.
* Beliefs: unchanged after "stay out"; `0` after an accommodation (a tough type never
  accommodates); after a fight, `postF`, Bayes' rule applied to the profile's own fighting
  probability `βs`, not to a deviator's. Where that fight has probability `0` (belief `0`) the
  posterior is set to `0`: a specification, written through Lean's `0 / 0 = 0`.

**Results.**
* `V`: the normal type's value under the profile, by backward recursion. `V_facts`: `V k p = 0`
  for `p < b^k`, `V k (b^k) = 1`, and `V k p ≥ a` for `p > b^k`.
* `incumbent_support` (sequential rationality of the normal incumbent at **every** post-entry
  node, including nodes where entry had probability `0`): it fights with positive probability
  only if fighting is a best continuation, and accommodates with positive probability only if
  accommodating is.
* `incumbent_optimal`: against the entrants' strategies and the belief rule, no behavioural
  strategy of the normal type that depends arbitrarily on the public history does better than
  `V`, from any state; `postEntry_optimal`: the same from any post-entry node.
* `entrant_best_reply`: each entrant best-replies to the fight probability that the belief and
  the profile imply; `fightProb_βs`: that fight probability is `KrepsWilson.kwFight`, so
  `KrepsWilson.deterred_iff` and `KrepsWilson.entry_rounds` describe this equilibrium.
* `postF_closed`: on path the posterior after a fight is `b^(k−1)` (mixing) or `p` (fighting for
  sure).
* `entry_prob_pos_iff`: with prior `μ`, entry has positive probability exactly in the final
  `⌊log μ / log b⌋` rounds. `KrepsWilson.K = ⌈log μ / log b⌉ − 1` counts the rounds in which entry
  is strictly profitable; the two differ by one exactly when `log μ / log b` is an integer
  `j ≥ 1` (that is, `μ = b^j`), where the entrant is indifferent and mixes.

**Not formalised.** Tremble-consistency of the off-path beliefs (the belief `0` after a fight at
belief `0`); the identification of the recursions `V` and `W` with expectations over an explicit
extensive-form tree (they are those expectations by construction, but no tree or measure is
built); the entrants' strategies are taken to depend on the history only through `(k, p)`.

## References
* D. M. Kreps & R. Wilson, *Reputation and imperfect information*, J. Econ. Theory 27 (1982),
  253–279.
* P. Milgrom & J. Roberts, *Predation, reputation, and entry deterrence*, J. Econ. Theory 27
  (1982), 280–312.
-/

namespace Unification.Signalling.GameTheory.KrepsWilsonEq

open KrepsWilson

noncomputable section

variable {a b : ℝ}

/-- DEFINITION. The normal incumbent's fighting probability after entry, `k` rounds left. -/
def βs (b : ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  if k ≤ 1 then 0 else if b ^ (k - 1) ≤ p then 1 else beta p (b ^ (k - 1))

/-- DEFINITION. The entrant's probability of entering, `k` rounds left. -/
def εs (a b : ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  if p < b ^ k then 1 else if p = b ^ k then 1 - 1 / a else 0

/-- DEFINITION. The belief after a fight: Bayes' rule on the profile's fighting probability. -/
def postF (b : ℝ) (k : ℕ) (p : ℝ) : ℝ := postFight p (βs b k p)

/-- DEFINITION. The normal type's value under the profile, `k` rounds left, belief `p`. -/
def V (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, p => (1 - εs a b (k + 1) p) * (a + V a b k p) +
      εs a b (k + 1) p * (βs b (k + 1) p * (-1 + V a b k (postF b (k + 1) p)) +
        (1 - βs b (k + 1) p) * V a b k 0)

theorem βs_one (p : ℝ) : βs b 1 p = 0 := by simp [βs]

theorem βs_succ_succ (n : ℕ) (p : ℝ) :
    βs b (n + 2) p = if b ^ (n + 1) ≤ p then 1 else beta p (b ^ (n + 1)) := by
  simp [βs]

/-- PROVED. The fighting probability is a probability. -/
theorem βs_mem (hb : 0 < b) (hb1 : b < 1) (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) :
    0 ≤ βs b k p ∧ βs b k p ≤ 1 := by
  unfold βs
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hq : 0 < b ^ (k - 1) := pow_pos hb _
    have hq1 : b ^ (k - 1) ≤ 1 := pow_le_one₀ hb.le hb1.le
    have hp1 : p < 1 := lt_of_lt_of_le (not_le.mp h2) hq1
    refine ⟨?_, (beta_lt_one_iff hp1 hq).mpr (not_le.mp h2) |>.le⟩
    unfold beta
    apply div_nonneg
    · nlinarith
    · have : 0 < 1 - p := by linarith
      positivity

/-- PROVED. The entry probability is a probability. -/
theorem εs_mem (ha : 1 < a) (k : ℕ) (p : ℝ) : 0 ≤ εs a b k p ∧ εs a b k p ≤ 1 := by
  have : 0 < 1 / a := by positivity
  have : 1 / a < 1 := by rw [div_lt_one (by linarith)]; exact ha
  have : a⁻¹ < 1 := by rwa [← one_div]
  have : 0 < a⁻¹ := by positivity
  unfold εs
  split_ifs <;> constructor <;> linarith

theorem εs_pos_iff (ha : 1 < a) (k : ℕ) (p : ℝ) : 0 < εs a b k p ↔ p ≤ b ^ k := by
  have : 1 / a < 1 := by rw [div_lt_one (by linarith)]; exact ha
  have : a⁻¹ < 1 := by rwa [← one_div]
  unfold εs
  split_ifs with h1 h2
  · simp [h1.le]
  · simp [h2]; linarith
  · simp only [lt_self_iff_false, false_iff, not_le]
    exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

theorem εs_lt_one_iff (ha : 1 < a) (k : ℕ) (p : ℝ) : εs a b k p < 1 ↔ b ^ k ≤ p := by
  have : 0 < 1 / a := by positivity
  unfold εs
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]; linarith
  · simp only [zero_lt_one, true_iff]; exact not_lt.mp h1

/-- PROVED. The posterior after a fight is a probability. -/
theorem postFight_mem {p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ0 : 0 ≤ β) :
    0 ≤ postFight p β ∧ postFight p β ≤ 1 := by
  unfold postFight fightProb
  have hd : p ≤ p + (1 - p) * β := by nlinarith
  exact ⟨div_nonneg hp0 (le_trans hp0 hd), div_le_one_of_le₀ hd (le_trans hp0 hd)⟩

theorem postF_mem (hb : 0 < b) (hb1 : b < 1) (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ postF b k p ∧ postF b k p ≤ 1 :=
  postFight_mem hp0 hp1 (βs_mem hb hb1 k hp0).1

/-- PROVED. On path, the posterior after a fight with `k ≥ 2` rounds left is `p` if the normal
type fights for sure, and `b^(k−1)` if it mixes. -/
theorem postF_closed (hb : 0 < b) (hb1 : b < 1) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    postF b (n + 2) p = if b ^ (n + 1) ≤ p then p else b ^ (n + 1) := by
  unfold postF
  rw [βs_succ_succ]
  split_ifs with h
  · exact postFight_one p
  · have hq1 : b ^ (n + 1) ≤ 1 := pow_le_one₀ hb.le hb1.le
    exact posterior_hits hp (lt_of_lt_of_le (not_le.mp h) hq1) (pow_pos hb _)

/-- PROVED. The fighting part of the entry branch vanishes below the threshold. -/
theorem entry_branch (hb : 0 < b) (hb1 : b < 1) (m : ℕ)
    (h2 : 1 ≤ m → V a b m (b ^ m) = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < b ^ m) :
    βs b (m + 1) p * (-1 + V a b m (postF b (m + 1) p)) = 0 := by
  cases m with
  | zero => simp [βs_one]
  | succ n =>
    rcases hp0.eq_or_lt with h0 | h0
    · subst h0
      rw [βs_succ_succ, ite_eq_right (not_le.mpr hp)]
      simp [beta]
    · rw [show n + 1 + 1 = n + 2 by ring, postF_closed hb hb1 n h0, ite_eq_right (not_le.mpr hp),
        h2 (by omega)]
      ring

/-- PROVED. The normal type's value: `0` below the threshold `b^k`, `1` at it, at least `a` above
it. -/
theorem V_facts (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) : ∀ m : ℕ,
    (∀ p, 0 ≤ p → p < b ^ m → V a b m p = 0) ∧ (1 ≤ m → V a b m (b ^ m) = 1) ∧
      (1 ≤ m → ∀ p, b ^ m < p → p ≤ 1 → a ≤ V a b m p)
  | 0 => ⟨fun _ _ _ => rfl, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  | m + 1 => by
    obtain ⟨h1, h2, h3⟩ := V_facts ha hb hb1 m
    have hnn : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ V a b m p := by
      intro p hp0 hp1
      cases m with
      | zero => exact le_rfl
      | succ n =>
        rcases lt_trichotomy p (b ^ (n + 1)) with h | h | h
        · rw [h1 p hp0 h]
        · rw [h, h2 (by omega)]; norm_num
        · linarith [h3 (by omega) p h hp1]
    have hV0 : V a b m 0 = 0 := h1 0 le_rfl (pow_pos hb m)
    have hlt : b ^ (m + 1) < b ^ m := pow_lt_pow_right_of_lt_one₀ hb hb1 (Nat.lt_succ_self m)
    have hpos : 0 < b ^ (m + 1) := pow_pos hb _
    refine ⟨?_, ?_, ?_⟩
    · intro p hp0 hp
      have hε : εs a b (m + 1) p = 1 := by simp [εs, hp]
      rw [V, hε, hV0, entry_branch hb hb1 m h2 hp0 (by linarith)]
      ring
    · intro _
      have hε : εs a b (m + 1) (b ^ (m + 1)) = 1 - 1 / a := by simp [εs]
      have ha0 : (1 : ℝ) / a * a = 1 := by field_simp
      rw [V, hε, hV0, entry_branch hb hb1 m h2 hpos.le hlt, h1 _ hpos.le hlt]
      linear_combination ha0
    · intro _ p hp hp1
      have hε : εs a b (m + 1) p = 0 := by
        simp [εs, not_lt.mpr hp.le, hp.ne']
      rw [V, hε]
      have := hnn p (by linarith) hp1
      linarith

/-- DEFINITION. Continuation value of fighting after entry, `m + 1` rounds left. -/
def QF (a b : ℝ) (m : ℕ) (p : ℝ) : ℝ := -1 + V a b m (postF b (m + 1) p)

/-- DEFINITION. Continuation value of accommodating after entry, `m + 1` rounds left. -/
def QA (a b : ℝ) (m : ℕ) : ℝ := V a b m 0

/-- BRIDGE (Kreps–Wilson, the normal incumbent's sequential rationality). At every post-entry node
`(m + 1, p)`, whether or not entry there had positive probability, the normal type fights with
positive probability only if fighting is a best continuation, and accommodates with positive
probability only if accommodating is. -/
theorem incumbent_support (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) (m : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (0 < βs b (m + 1) p → QA a b m ≤ QF a b m p) ∧
      (βs b (m + 1) p < 1 → QF a b m p ≤ QA a b m) := by
  obtain ⟨h1, h2, h3⟩ := V_facts ha hb hb1 m
  have hQA : QA a b m = 0 := h1 0 le_rfl (pow_pos hb m)
  rw [hQA]
  unfold QF
  cases m with
  | zero =>
    rw [βs_one]
    exact ⟨fun h => absurd h (lt_irrefl 0), fun _ => by simp [V]⟩
  | succ n =>
    rcases hp0.eq_or_lt with h0 | h0
    · subst h0
      have hβ : βs b (n + 1 + 1) 0 = 0 := by
        rw [show n + 1 + 1 = n + 2 by ring, βs_succ_succ, ite_eq_right (not_le.mpr (pow_pos hb _))]
        simp [beta]
      have hpf : postF b (n + 1 + 1) 0 = 0 := by simp [postF, postFight]
      rw [hβ, hpf, h1 0 le_rfl (pow_pos hb _)]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun _ => by norm_num⟩
    · rw [show n + 1 + 1 = n + 2 by ring, postF_closed hb hb1 n h0, βs_succ_succ]
      split_ifs with hq
      · refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 1)⟩
        rcases hq.eq_or_lt with he | hlt
        · rw [← he, h2 (by omega)]; norm_num
        · linarith [h3 (by omega) p hlt hp1]
      · rw [h2 (by omega)]
        exact ⟨fun _ => by norm_num, fun _ => by norm_num⟩

/-- PROVED. A mixture that puts weight only on best options is at least any other mixture. -/
theorem mix_le {x y β τ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hs : (0 < β → y ≤ x) ∧ (β < 1 → x ≤ y)) : τ * x + (1 - τ) * y ≤ β * x + (1 - β) * y := by
  rcases lt_trichotomy x y with h | h | h
  · have : β = 0 := by
      by_contra hne
      linarith [hs.1 (lt_of_le_of_ne hβ0 (Ne.symm hne))]
    subst this
    nlinarith
  · subst h; nlinarith
  · have : β = 1 := by
      by_contra hne
      linarith [hs.2 (lt_of_le_of_ne hβ1 hne)]
    subst this
    nlinarith

/-- DEFINITION. Public outcomes of a round. -/
inductive Out
  | out
  | acc
  | fight

/-- DEFINITION. The normal type's value from state `(k, p)` at public history `h` when it fights
after entry with probability `τ h`, an arbitrary function of the public history, while entrants
and beliefs follow the profile. -/
def W (a b : ℝ) (τ : List Out → ℝ) : ℕ → ℝ → List Out → ℝ
  | 0, _, _ => 0
  | k + 1, p, h => (1 - εs a b (k + 1) p) * (a + W a b τ k p (h ++ [.out])) +
      εs a b (k + 1) p * (τ h * (-1 + W a b τ k (postF b (k + 1) p) (h ++ [.fight])) +
        (1 - τ h) * W a b τ k 0 (h ++ [.acc]))

/-- PROVED. At a post-entry node `(m + 1, p)`, if no deviation beats `V` with `m` rounds left,
no deviation beats the profile's continuation there. -/
theorem post_le (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) {τ : List Out → ℝ}
    (hτ : ∀ h, 0 ≤ τ h ∧ τ h ≤ 1) (m : ℕ)
    (hW : ∀ (p : ℝ) (h : List Out), 0 ≤ p → p ≤ 1 → W a b τ m p h ≤ V a b m p)
    {p : ℝ} (h : List Out) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    τ h * (-1 + W a b τ m (postF b (m + 1) p) (h ++ [.fight])) +
        (1 - τ h) * W a b τ m 0 (h ++ [.acc]) ≤
      βs b (m + 1) p * QF a b m p + (1 - βs b (m + 1) p) * QA a b m := by
  have hpf := postF_mem hb hb1 (m + 1) hp0 hp1
  have iF := hW _ (h ++ [.fight]) hpf.1 hpf.2
  have iA := hW 0 (h ++ [.acc]) le_rfl zero_le_one
  have step : τ h * (-1 + W a b τ m (postF b (m + 1) p) (h ++ [.fight])) +
      (1 - τ h) * W a b τ m 0 (h ++ [.acc]) ≤ τ h * QF a b m p + (1 - τ h) * QA a b m := by
    unfold QF QA
    have := (hτ h).1
    have : 0 ≤ 1 - τ h := by linarith [(hτ h).2]
    nlinarith
  exact le_trans step (mix_le (βs_mem hb hb1 _ hp0).1 (βs_mem hb hb1 _ hp0).2 (hτ h).1
    (hτ h).2 (incumbent_support ha hb hb1 m hp0 hp1))

/-- BRIDGE (Kreps–Wilson, the normal incumbent's optimality). No behavioural strategy of the
normal type, depending arbitrarily on the public history, does better than `V` from any state,
given the entrants' strategies and the belief rule. -/
theorem incumbent_optimal (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) {τ : List Out → ℝ}
    (hτ : ∀ h, 0 ≤ τ h ∧ τ h ≤ 1) : ∀ (m : ℕ) (p : ℝ) (h : List Out), 0 ≤ p → p ≤ 1 →
      W a b τ m p h ≤ V a b m p
  | 0, p, h, _, _ => by simp [W, V]
  | m + 1, p, h, hp0, hp1 => by
    have hpost := post_le ha hb hb1 hτ m (incumbent_optimal ha hb hb1 hτ m) h hp0 hp1
    have iO := incumbent_optimal ha hb hb1 hτ m p (h ++ [.out]) hp0 hp1
    have hε := εs_mem (b := b) ha (m + 1) p
    rw [W, V]
    unfold QF QA at hpost
    have := mul_le_mul_of_nonneg_left hpost hε.1
    have : 0 ≤ 1 - εs a b (m + 1) p := by linarith [hε.2]
    nlinarith

/-- BRIDGE (Kreps–Wilson). From every post-entry node `(m + 1, p)`, including those reached with
probability `0`, no behavioural deviation by the normal type beats the profile's continuation. -/
theorem postEntry_optimal (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) {τ : List Out → ℝ}
    (hτ : ∀ h, 0 ≤ τ h ∧ τ h ≤ 1) (m : ℕ) {p : ℝ} (h : List Out) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    τ h * (-1 + W a b τ m (postF b (m + 1) p) (h ++ [.fight])) +
        (1 - τ h) * W a b τ m 0 (h ++ [.acc]) ≤
      βs b (m + 1) p * QF a b m p + (1 - βs b (m + 1) p) * QA a b m :=
  post_le ha hb hb1 hτ m (incumbent_optimal ha hb hb1 hτ m) h hp0 hp1

/-- PROVED. The fight probability implied by the belief and the profile is `kwFight`. -/
theorem fightProb_βs (hb : 0 < b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp1 : p ≤ 1) : fightProb p (βs b k p) = kwFight b k p := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero =>
    rw [βs_one]
    unfold kwFight fightProb
    simp only [zero_add, Nat.sub_self, pow_zero, mul_zero, add_zero]
    split_ifs with h
    · linarith
    · simp
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by ring, βs_succ_succ]
    unfold kwFight
    simp only [show n + 2 - 1 = n + 1 by omega]
    split_ifs with h
    · unfold fightProb; ring
    · have hq1 : b ^ (n + 1) ≤ 1 := pow_le_one₀ hb.le hb1.le
      exact fightProb_beta (lt_of_lt_of_le (not_le.mp h) hq1) (pow_pos hb _)

/-- BRIDGE (Kreps–Wilson, the entrants' sequential rationality). With `k ≥ 1` rounds left and
belief `p`, the entrant enters with positive probability only if entering pays at least `0`
against the implied fight probability, and stays out with positive probability only if
entering pays at most `0`. -/
theorem entrant_best_reply (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp1 : p ≤ 1) :
    (0 < εs a b k p → 0 ≤ entryPay b (fightProb p (βs b k p))) ∧
      (εs a b k p < 1 → entryPay b (fightProb p (βs b k p)) ≤ 0) := by
  rw [fightProb_βs hb hb1 hk hp1, εs_pos_iff ha, εs_lt_one_iff ha, entryPay_eq]
  have hpow : b ^ k = b * b ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hq : 0 < b ^ (k - 1) := pow_pos hb _
  unfold kwFight
  split_ifs with h
  · refine ⟨fun hpk => ?_, fun _ => by linarith⟩
    have : b * b ^ (k - 1) < b ^ (k - 1) := by nlinarith
    linarith
  · constructor
    · intro hpk
      rw [sub_nonneg, div_le_iff₀ hq, ← hpow]; exact hpk
    · intro hpk
      rw [sub_nonpos, le_div_iff₀ hq, ← hpow]; exact hpk

/-- PROVED. The normal type fights early entrants for sure: with `k ≥ 2` rounds left and
`p ≥ b^(k−1)`. -/
theorem normal_fights_early {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp : b ^ (k - 1) ≤ p) :
    βs b k p = 1 := by
  unfold βs
  rw [ite_eq_right (by omega), ite_eq_left hp]

/-- PROVED. With prior `μ` (the belief before any entry), entry has positive probability with
`k` rounds left iff `k ≤ ⌊log μ / log b⌋`: exactly the final `⌊log μ / log b⌋` rounds. -/
theorem entry_prob_pos_iff (ha : 1 < a) (hb : 0 < b) (hb1 : b < 1) {μ : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (k : ℕ) : 0 < εs a b k μ ↔ k ≤ ⌊Real.log μ / Real.log b⌋₊ := by
  rw [εs_pos_iff ha]
  have hlb : Real.log b < 0 := Real.log_neg hb hb1
  have hx : 0 ≤ Real.log μ / Real.log b :=
    div_nonneg_of_nonpos (Real.log_nonpos hμ.le hμ1) hlb.le
  have key : b ^ k < μ ↔ ⌊Real.log μ / Real.log b⌋₊ < k := by
    rw [Nat.floor_lt hx, div_lt_iff_of_neg hlb, ← Real.log_pow,
      Real.log_lt_log_iff (pow_pos hb k) hμ]
  rw [← not_lt, key, not_lt]

end

end Unification.Signalling.GameTheory.KrepsWilsonEq

#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.V_facts
#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.incumbent_support
#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.incumbent_optimal
#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.postEntry_optimal
#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.entrant_best_reply
#print axioms Unification.Signalling.GameTheory.KrepsWilsonEq.entry_prob_pos_iff
