/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Axelrod.CollectiveStability

set_option linter.unusedSectionVars false

/-!
# Cluster Invasion, the Ratchet, and the Live-and-Let-Live Illustration

Formalises Axelrod's cluster-invasion analysis (1984, Ch. 3 and Appendix B, Propositions 6–7
[verify prop. numbers]) in the general infinitely repeated Prisoner's Dilemma `S < P < R < T`
with continuation probability `0 ≤ w < 1`, plus the stylised live-and-let-live illustration
(Axelrod 1984, Ch. 4).

Model (small mutant cluster): members of a small cluster playing `mutant` interact with other
cluster members a fraction `p ∈ [0, 1]` of the time and with residents playing `resident` a
fraction `1 - p` of the time, earning `p * V(mutant, mutant) + (1 - p) * V(mutant, resident)`.
Because the cluster is small, a typical resident interacts almost exclusively with residents
and earns `V(resident, resident)`. The cluster invades iff its payoff strictly exceeds
`V(resident, resident)`.

Main results:
* `tft_invades_allD_cluster_iff` (BRIDGE; Axelrod 1984, Prop. 6 [verify]): a `p`-cluster of
  tit-for-tat invades always-defect iff `p > (1 - w)(P - S) / ((R - P) + (1 - w)(P - S))`.
* `minClusterShare_bounds`, `minClusterShare_antitone_w` (PROVED): this minimal invading
  cluster share lies strictly in `(0, 1)` for every `0 ≤ w < 1`, and strictly decreases as the
  continuation probability `w` rises.
* `nice_collectivelyStable_no_cluster_invasion` (BRIDGE; Axelrod 1984, Prop. 7 [verify]):
  no cluster of any pure strategy `τ : Strat` can invade a collectively stable nice strategy
  `σ` at any `p ∈ [0, 1]` (because pure symmetric self-play `(τ, τ)` plays only diagonal pairs
  `(C, C)` or `(D, D)` and therefore earns at most `R / (1 - w)`).
* `allD_cannot_invade_tft_by_cluster` (PROVED, cf. Axelrod 1984 Prop. 7; the ratchet for
  TFT against ALLD): once `w ≥ (T - R) / (T - P)`,
  clustered defectors cannot invade tit-for-tat for any `p ∈ [0, 1]`, and earn strictly less
  for every `p ∈ (0, 1]`.
* `trench_static_stable`, `trench_rotation_unstable` (ILLUSTRATION): canonical payoff witness
  `(T, R, P, S) = (5, 3, 1, 0)` where the collective-stability threshold is `2 / 3`: at
  `w = 9 / 10` tit-for-tat is collectively stable with minimal invading cluster share `1 / 21`
  and uninvadable by defector clusters; at `w = 1 / 2` it loses collective stability.

## Live-and-let-live reading (THESIS, not proved here)
Axelrod (1984, Ch. 4, drawing on Ashworth 1980 [verify]) reads the informal truces in static
World War I trench sectors as an instance of the repeated-game condition: fixed opposing units
face high `w` (making restraint collectively stable and small clusters able to initiate it),
whereas command-ordered unit rotation lowers `w` below threshold and ordered raids force
defection. Contrast conceptually with the war modules in this repository (Lanchester attrition
and group-level altruism in conflict), which model force ratios and coalition competition rather
than pairwise repeated restraint between stationary opponents.

## References
* R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), Ch. 3–4 and Appendix B [verify].
* T. Ashworth, *Trench Warfare 1914–1918: The Live and Let Live System*, Macmillan (1980) [verify].
-/

open Unification.Signalling.GameTheory.GrimTrigger
open Unification.Signalling.GameTheory.CooperationRules

namespace Unification.Signalling.GameTheory.Reciprocity

noncomputable section

/-! ### Cluster invasion definitions -/

/-- DEFINITION. Expected payoff of a member of a mutant cluster that interacts with other
cluster members a fraction `p` of the time and with residents `1 - p` of the time. -/
def clusterPayoff (p vBB vBA : ℝ) : ℝ := p * vBB + (1 - p) * vBA

/-- DEFINITION. A small `p`-cluster of `mutant` invades a native population of `resident`
(Axelrod 1984, Ch. 3 / Appendix B) iff its expected payoff strictly exceeds `V(resident, resident)`. -/
def ClusterInvades (T R P S w p : ℝ) (mutant resident : Strat) : Prop :=
  payoff T R P S w resident resident <
    clusterPayoff p (payoff T R P S w mutant mutant) (payoff T R P S w mutant resident)

/-- DEFINITION. Exact minimal internal interaction share `p` for a tit-for-tat cluster to invade
always-defect: `(1 - w)(P - S) / ((R - P) + (1 - w)(P - S))`. -/
def minClusterShare (R P S w : ℝ) : ℝ :=
  (1 - w) * (P - S) / ((R - P) + (1 - w) * (P - S))

/-- BRIDGE (Axelrod 1984, Prop. 6 [verify]). In the repeated Prisoner's Dilemma with
`S < P < R < T` and `0 ≤ w < 1`, a `p`-cluster of tit-for-tat invades always-defect iff
`p > minClusterShare R P S w = (1 - w)(P - S) / ((R - P) + (1 - w)(P - S))`. -/
theorem tft_invades_allD_cluster_iff {T R P S w p : ℝ}
    (hSP : S < P) (hPR : P < R) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ClusterInvades T R P S w p tft allD ↔ minClusterShare R P S w < p := by
  have h1w : 0 < 1 - w := by linarith
  have hPS : 0 < P - S := by linarith
  have hRP : 0 < R - P := by linarith
  have hden : 0 < (R - P) + (1 - w) * (P - S) := by nlinarith
  unfold ClusterInvades clusterPayoff minClusterShare
  rw [payoff_allD_allD hw0 hw1, payoff_tft_tft hw0 hw1, payoff_tft_allD hw0 hw1,
    div_lt_iff₀ hden]
  have hid : p * (R / (1 - w)) + (1 - p) * (S + w * (P / (1 - w))) - P / (1 - w) =
      (p * ((R - P) + (1 - w) * (P - S)) - (1 - w) * (P - S)) / (1 - w) := by
    field_simp; ring
  constructor
  · intro h
    have hpos : 0 < (p * ((R - P) + (1 - w) * (P - S)) - (1 - w) * (P - S)) / (1 - w) := by
      linarith
    have hnum : 0 < p * ((R - P) + (1 - w) * (P - S)) - (1 - w) * (P - S) := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle h1w.le]
    linarith
  · intro h
    have hpos : 0 < (p * ((R - P) + (1 - w) * (P - S)) - (1 - w) * (P - S)) / (1 - w) :=
      div_pos (by linarith) h1w
    linarith

/-- PROVED. For `S < P < R` and `0 ≤ w < 1`, the minimal invading cluster share lies strictly
between `0` and `1`: some cluster can always invade `allD`, and a single isolated `tft` mutant
(`p = 0`) never can. -/
theorem minClusterShare_bounds {R P S w : ℝ}
    (hSP : S < P) (hPR : P < R) (hw1 : w < 1) :
    0 < minClusterShare R P S w ∧ minClusterShare R P S w < 1 := by
  have h1w : 0 < 1 - w := by linarith
  have hPS : 0 < P - S := by linarith
  have hRP : 0 < R - P := by linarith
  have hnum : 0 < (1 - w) * (P - S) := mul_pos h1w hPS
  have hden : 0 < (R - P) + (1 - w) * (P - S) := by linarith
  unfold minClusterShare
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- PROVED. Increasing the continuation probability `w` strictly reduces the minimal cluster
share needed for tit-for-tat to invade always-defect. -/
theorem minClusterShare_antitone_w {R P S w₁ w₂ : ℝ}
    (hSP : S < P) (hPR : P < R) (hw12 : w₁ < w₂) (hw2 : w₂ < 1) :
    minClusterShare R P S w₂ < minClusterShare R P S w₁ := by
  have hPS : 0 < P - S := by linarith
  have hRP : 0 < R - P := by linarith
  have h1w1 : 0 < 1 - w₁ := by linarith
  have h1w2 : 0 < 1 - w₂ := by linarith
  have hd1 : 0 < (R - P) + (1 - w₁) * (P - S) := by nlinarith
  have hd2 : 0 < (R - P) + (1 - w₂) * (P - S) := by nlinarith
  unfold minClusterShare
  rw [div_lt_div_iff₀ hd2 hd1]
  have hdiff : (1 - w₁) * (P - S) * ((R - P) + (1 - w₂) * (P - S)) -
      (1 - w₂) * (P - S) * ((R - P) + (1 - w₁) * (P - S)) =
      (w₂ - w₁) * (P - S) * (R - P) := by ring
  have hpos : 0 < (w₂ - w₁) * (P - S) * (R - P) := by positivity
  linarith

/-! ### Nice strategies and the ratchet (Axelrod Prop. 7) -/

/-- DEFINITION. A strategy is nice (never first to defect) if it cooperates after every clean
history (every history in which both players have always cooperated). -/
def IsNice (σ : Strat) : Prop := ∀ h : Hist, Clean h → σ h = .C

theorem tft_isNice : IsNice tft := by
  intro h hh
  cases h with
  | nil => rfl
  | cons x xs =>
    have hx : x = (.C, .C) := hh x List.mem_cons_self
    subst hx; rfl

theorem allC_isNice : IsNice allC := by
  intro h _; cases h <;> rfl

theorem grim_isNice : IsNice grim := by
  intro h hh; simp [grim, hh]

/-- PROVED. Two nice strategies always play `(C, C)` in every round. -/
theorem symHist_nice_clean {σ τ : Strat} (hσ : IsNice σ) (hτ : IsNice τ) (t : ℕ) :
    Clean (symHist σ τ t) := by
  induction t with
  | zero => intro x hx; cases hx
  | succ t ih =>
    rw [symHist_succ]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Prod.ext (hσ _ ih) (hτ _ ((clean_swapH _).mpr ih))
    · exact ih x hx

theorem symPlay_nice_nice {σ τ : Strat} (hσ : IsNice σ) (hτ : IsNice τ) (t : ℕ) :
    symPlay σ τ t = (.C, .C) := by
  have hc := symHist_nice_clean hσ hτ t
  exact Prod.ext (hσ _ hc) (hτ _ ((clean_swapH _).mpr hc))

theorem payoff_nice_nice {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (T R P S : ℝ)
    {σ τ : Strat} (hσ : IsNice σ) (hτ : IsNice τ) :
    payoff T R P S w σ τ = R / (1 - w) := by
  unfold payoff
  rw [← disc_const hw0 hw1 R]
  unfold disc
  exact tsum_congr fun t => by simp [symPlay_nice_nice hσ hτ t, u]

/-- PROVED. In pure symmetric self-play `(τ, τ)`, every round is diagonal `(C, C)` or `(D, D)`,
so no pure strategy can earn more than `R / (1 - w)` against itself when `P ≤ R`. -/
theorem self_play_payoff_le_R {T R P S w : ℝ}
    (hPR : P ≤ R) (hw0 : 0 ≤ w) (hw1 : w < 1) (τ : Strat) :
    payoff T R P S w τ τ ≤ R / (1 - w) := by
  rw [payoff, ← disc_const hw0 hw1 R]
  refine disc_mono hw0 hw1 (M := |T| + |R| + |P| + |S|)
    (fun t => u_bound T R P S _ _) (fun _ => by
      linarith [abs_nonneg T, abs_nonneg P, abs_nonneg S]) fun t => ?_
  have heq := symPlay_self_eq τ t
  rw [← heq]
  cases (symPlay τ τ t).1 <;> simp [u, hPR]

/-- BRIDGE (Axelrod 1984, Prop. 7 [verify] — the general ratchet). If a nice strategy `σ` is
collectively stable, then no cluster of any pure strategy `τ : Strat` can invade `σ` at any
cluster share `p ∈ [0, 1]`. -/
theorem nice_collectivelyStable_no_cluster_invasion {T R P S w p : ℝ}
    (hPR : P ≤ R) (hw0 : 0 ≤ w) (hw1 : w < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {σ : Strat} (hNice : IsNice σ) (hCS : IsCollectivelyStable T R P S w σ)
    (τ : Strat) :
    ¬ ClusterInvades T R P S w p τ σ := by
  unfold ClusterInvades clusterPayoff
  have hσσ : payoff T R P S w σ σ = R / (1 - w) := payoff_nice_nice hw0 hw1 T R P S hNice hNice
  have hττ : payoff T R P S w τ τ ≤ payoff T R P S w σ σ := by
    rw [hσσ]; exact self_play_payoff_le_R hPR hw0 hw1 τ
  have hτσ : payoff T R P S w τ σ ≤ payoff T R P S w σ σ := hCS τ
  have h1 : p * payoff T R P S w τ τ ≤ p * payoff T R P S w σ σ :=
    mul_le_mul_of_nonneg_left hττ hp0
  have h2 : (1 - p) * payoff T R P S w τ σ ≤ (1 - p) * payoff T R P S w σ σ :=
    mul_le_mul_of_nonneg_left hτσ (by linarith)
  linarith

/-- PROVED (cf. Axelrod 1984, Prop. 7 [verify] — the ratchet for TFT vs ALLD). Whenever
`w ≥ (T - R) / (T - P)`, clustered defectors cannot invade tit-for-tat at any `p ∈ [0, 1]`,
and earn strictly less than resident tit-for-tat whenever `p ∈ (0, 1]`. -/
theorem allD_cannot_invade_tft_by_cluster {T R P S w p : ℝ}
    (hPR : P < R) (hRT : R < T) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hw : (T - R) / (T - P) ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ¬ ClusterInvades T R P S w p allD tft ∧
      (0 < p → clusterPayoff p (payoff T R P S w allD allD) (payoff T R P S w allD tft) <
        payoff T R P S w tft tft) := by
  have h1w : 0 < 1 - w := by linarith
  have hTP : 0 < T - P := by linarith
  have hcond : T - R ≤ w * (T - P) := (div_le_iff₀ hTP).mp hw
  have hDD_lt : payoff T R P S w allD allD < payoff T R P S w tft tft := by
    rw [payoff_allD_allD hw0 hw1, payoff_tft_tft hw0 hw1]
    exact div_lt_div_of_pos_right hPR h1w
  have hDT_le : payoff T R P S w allD tft ≤ payoff T R P S w tft tft := by
    rw [payoff_allD_tft hw0 hw1, payoff_tft_tft hw0 hw1]
    have hdiff : R / (1 - w) - (T + w * (P / (1 - w))) =
        (w * (T - P) - (T - R)) / (1 - w) := by
      field_simp; ring
    have hnn : 0 ≤ (w * (T - P) - (T - R)) / (1 - w) := div_nonneg (by linarith) h1w.le
    linarith
  constructor
  · unfold ClusterInvades clusterPayoff
    have h1 : p * payoff T R P S w allD allD ≤ p * payoff T R P S w tft tft :=
      mul_le_mul_of_nonneg_left hDD_lt.le hp0
    have h2 : (1 - p) * payoff T R P S w allD tft ≤ (1 - p) * payoff T R P S w tft tft :=
      mul_le_mul_of_nonneg_left hDT_le (by linarith)
    linarith
  · intro hppos
    unfold clusterPayoff
    have h1 : p * payoff T R P S w allD allD < p * payoff T R P S w tft tft :=
      mul_lt_mul_of_pos_left hDD_lt hppos
    have h2 : (1 - p) * payoff T R P S w allD tft ≤ (1 - p) * payoff T R P S w tft tft :=
      mul_le_mul_of_nonneg_left hDT_le (by linarith)
    linarith

/-! ### Live-and-let-live stylised illustration (Axelrod 1984, Ch. 4) -/

/-- ILLUSTRATION. Canonical Prisoner's Dilemma payoffs `(T, R, P, S) = (5, 3, 1, 0)`:
the collective-stability threshold for tit-for-tat is `2 / 3`. -/
theorem canonical_tft_threshold :
    max (((5 : ℝ) - 3) / (5 - 1)) ((5 - 3) / (3 - 0)) = 2 / 3 := by
  norm_num

/-- ILLUSTRATION (stylised static-sector regime; empirical mapping to WW1 trenches is THESIS).
At canonical payoffs `(5, 3, 1, 0)` and high continuation probability `w = 9 / 10`:
tit-for-tat is collectively stable, its minimal cluster share to invade always-defect is `1 / 21`,
and no cluster of defectors can invade tit-for-tat. -/
theorem trench_static_stable :
    IsCollectivelyStable 5 3 1 0 (9 / 10) tft ∧
      minClusterShare 3 1 0 (9 / 10) = 1 / 21 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ¬ ClusterInvades 5 3 1 0 (9 / 10) p allD tft := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tft_collectivelyStable_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), canonical_tft_threshold]
    norm_num
  · unfold minClusterShare; norm_num
  · intro p hp0 hp1
    exact (allD_cannot_invade_tft_by_cluster (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp0 hp1).1

/-- ILLUSTRATION (stylised high-turnover regime; empirical mapping to unit rotation is THESIS).
At canonical payoffs `(5, 3, 1, 0)` and low continuation probability `w = 1 / 2` (below `2 / 3`),
tit-for-tat is not collectively stable. -/
theorem trench_rotation_unstable :
    ¬ IsCollectivelyStable 5 3 1 0 (1 / 2) tft := by
  rw [tft_collectivelyStable_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), canonical_tft_threshold]
  norm_num

end

end Unification.Signalling.GameTheory.Reciprocity

#print axioms Unification.Signalling.GameTheory.Reciprocity.tft_invades_allD_cluster_iff
#print axioms Unification.Signalling.GameTheory.Reciprocity.minClusterShare_bounds
#print axioms Unification.Signalling.GameTheory.Reciprocity.minClusterShare_antitone_w
#print axioms Unification.Signalling.GameTheory.Reciprocity.nice_collectivelyStable_no_cluster_invasion
#print axioms Unification.Signalling.GameTheory.Reciprocity.allD_cannot_invade_tft_by_cluster
#print axioms Unification.Signalling.GameTheory.Reciprocity.trench_static_stable
#print axioms Unification.Signalling.GameTheory.Reciprocity.trench_rotation_unstable
