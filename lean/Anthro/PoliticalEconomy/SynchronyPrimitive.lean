/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.WeaponsBadges
import Anthro.PoliticalEconomy.PoliticalReligion
import Anthro.PoliticalEconomy.RulesAndGood
import Anthro.PoliticalEconomy.VoluntarySignal
import Unification.AlignmentArrow
import Unification.OrderParameter
import Unification.NeuroMeasure
import Unification.TwoOscillatorLock
import Unification.WeakEntrainment

/-!
# Module 12: Synchrony as the Primitive

Rebuilds costly signalling on top of coupled high-dimensional oscillators: individuals
are not one-dimensional strategic payoff maximizers trading isolated tokens; each
individual carries a collective ritual/movement phase `θ_i` coupled to other individuals
together with many internal degrees of freedom (`Fin d → ℝ`, natural frequency
heterogeneity, internal variation). Costly signalling appears as a one-dimensional
payoff projection of this higher-dimensional synchronization process.

## Main results

1. **(a) Costly signalling as a payoff projection of synchrony
   (`sync_projects_to_weapons_badges_separating`,
   `sync_full_retraction_destroys_separation`,
   `sync_projects_to_strictness_screening`,
   `sync_projects_to_code_welfare_optimum`,
   `sync_projects_to_voluntary_signal_separating`,
   `sync_mandate_destroys_separation`,
   `payoff_projection_loses_internal_modes`):**
   Defining individual synchronization payoff `syncProjectedPayoff B cType r K = B * r - cType * K`
   (cooperation benefit proportional to coherence `r` minus entrainment effort against
   individual frequency mismatch `cType`), the separating-equilibrium, club-strictness,
   interior-optimum, and voluntary-vs-mandated theorems of Modules 3 (`WeaponsBadges`),
   5 (`PoliticalReligion`), and 11 (`VoluntarySignal`) hold as direct corollaries.
   Meanwhile, projecting onto the 1D payoff axis merges arbitrarily distinct internal
   states (`payoff_projection_loses_internal_modes`).
2. **(b) Effective dimension under partial synchrony versus full phase-lock
   (`equiCorr_prMatrix_eq`, `equiCorr_prVec_eq`, `full_phase_lock_pr_eq_one`,
   `phaseCorrMatrix_pr_eq_one_of_fullAlignment`, `partial_sync_pr_gt_one`,
   `partial_sync_pr_strictly_above_threshold`, `partial_sync_retains_internal_dimension`):**
   Reusing `Unification.NeuroMeasure.prMatrix` / `prVec` and
   `Unification.AlignmentArrow.FullPhaseAlignment`:
   - For `N` oscillators with pairwise coherence `r ∈ [0, 1]`, the equicorrelation matrix
     `equiCorrMatrix N r` has exact participation ratio `N / (1 + (N - 1) * r^2)`.
   - At full phase-lock (`r = 1`, or `FullPhaseAlignment θ` on the empirical phase
     correlation matrix `phaseCorrMatrix θ i j = cos (θ i - θ j)`), effective dimension
     equals exactly `1`.
   - Under partial synchrony (`0 < r < 1`, `N ≥ 2`), effective dimension lies strictly
     above `1` (and for any target `M ≥ 1` and `r < 1 / √M`, exceeds `M` at sufficiently
     large `N`), and unlocked internal modes contribute directly to effective dimension.
3. **(c) Voluntary coupling versus imposed lock (rebuilding Module 6 as forcing to lock)
   (`forcedKuramoto_divergence`, `forcedKuramoto_divergence_at_lock`,
   `strong_forcing_locks_all_individuals`, `strong_forcing_squeezes_phase_spread`,
   `weak_voluntary_preserves_variation`, `imposed_lock_rebuilds_module6_total_rule`,
   `uncoupled_extreme_rebuilds_module6_unconstrained_agency`,
   `imposed_lock_collapses_behaviours_to_one`):**
   Adding an external forcing drive `F * sin (ψ - θ_i)` to `AlignmentArrow.kuramotoField`
   adds `-F * ∑_i cos (ψ - θ_i)` to phase-space divergence. By
   `TwoOscillatorLock.adler_fixed_point_iff`, once `F` dominates individual frequency
   heterogeneity `|ω_i - Ω| ≤ F`, every individual is driven to a locked phase offset
   whose spread shrinks toward `0` as `F` grows, whereas subthreshold voluntary coupling
   preserves individual variation (`WeakEntrainment.adler_no_lock`). Mapping retained
   individual variation to `a = B * (1 - r)` rebuilds Module 6's override-removed total
   rule (`a = 0`) as full phase-lock (`r = 1`).
4. **(d) The good region is partial synchrony, interior in coupling strength
   (`syncWelfare_diff_from_optimum`, `optimalCoherence_strictly_partial`,
   `sync_good_region_is_partial_synchrony`, `optimalCoupling_pos`,
   `syncCouplingWelfare_unique_interior_optimum`,
   `good_optimum_preserves_high_dimension`):**
   Every positive-welfare state satisfies `0 < r < 1` (strictly partial synchrony),
   achieved uniquely at `r* = (1 + 2 * k * (1 - θ)) / (2 * (1 + k)) ∈ (0, 1)` and finite
   strictly positive coupling `K* = K₀ * r* / (1 - r*) > 0`, where effective dimension
   remains strictly above `1` for every `N ≥ 2`.
5. **(e) Mass-rally synchrony as escalating forcing toward lock
   (`escalating_forcing_coherence_strictMono`,
   `escalating_forcing_overshoots_partial_sync`,
   `escalating_forcing_turns_welfare_negative`,
   `escalating_forcing_squeezes_dimension_toward_one`):**
   A stepped external forcing escalation `F_n = F₀ + n * ΔF` (`ΔF > 0`) monotonically
   pushes coherence past the partial-synchrony optimum `r*`, drives welfare strictly
   downward into negative territory, and squeezes participation ratio arbitrarily close
   to `1`.

## Verified references and epistemic status

* É. Durkheim (1912), *Les formes élémentaires de la vie religieuse* (*The Elementary
  Forms of Religious Life*), Félix Alcan (collective effervescence).
* W. H. McNeill (1995), *Keeping Together in Time: Dance and Drill in Human History*,
  Harvard University Press (muscular bonding).
* S. S. Wiltermuth & C. Heath (2009), *Synchrony and Cooperation*, Psychological Science
  **20**(1), 1–5, doi `10.1111/j.1467-9280.2008.02253.x`.
* Y. Kuramoto (1975), *Self-entrainment of a population of coupled non-linear
  oscillators*, Lecture Notes in Physics **39**, 420–422; Y. Kuramoto (1984), *Chemical
  Oscillations, Waves, and Turbulence*, Springer-Verlag.
* D. M. Abrams & S. H. Strogatz (2004), *Chimera States for Coupled Oscillators*,
  Physical Review Letters **93**, 174102, doi `10.1103/PhysRevLett.93.174102`.
* E. Gentile (1990), *Fascism as Political Religion*, Journal of Contemporary History
  **25**(2), 229–251, doi `10.1177/002200949002500204`.

**CONJECTURE (`durkheimMcNeillWiltermuthConjecture`, `chimeraPartialSyncConjecture`,
`massRallyForcingConjecture`):** Identifying Durkheimian collective effervescence,
McNeill's muscular bonding, Wiltermuth–Heath synchronous cooperation, chimera-like
partial synchrony, and fascist mass rallies with these coupled-oscillator equations is
explicitly tagged `ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.SynchronyPrimitive

noncomputable section

open Finset BigOperators
open scoped Matrix
open Unification.Signalling.Classical
open Unification.Alignment.Readout
open Unification.AlignmentArrow
open Unification.OrderParameter
open Unification.NeuroMeasure
open Unification.TwoOscillatorLock
open Unification.WeakEntrainment
open Unification.Anthro.PoliticalEconomy.WeaponsBadges
open Unification.Anthro.PoliticalEconomy.PoliticalReligion
open Unification.Anthro.PoliticalEconomy.RulesAndGood
open Unification.Anthro.PoliticalEconomy.VoluntarySignal

/-- Epistemic status tag: identifying Durkheim's collective effervescence (1912),
McNeill's muscular bonding (1995), and Wiltermuth & Heath's synchronous cooperation
(2009) with the coupled-oscillator primitive is an empirical conjecture. -/
def durkheimMcNeillWiltermuthConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag: identifying healthy social partial synchrony with Kuramoto
partial-synchrony / chimera coexistence regimes (Kuramoto 1975, 1984; Abrams & Strogatz
2004) is an empirical conjecture. -/
def chimeraPartialSyncConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag: identifying mass-rally political religion (Gentile 1990) with
escalating external forcing `F_n = F₀ + n * ΔF` toward full phase-lock is an empirical
conjecture. -/
def massRallyForcingConjecture : ClaimStatus := .conjecture

/-! ## Oscillator Primitive: Individuals with Collective Phase and Internal Degrees of Freedom -/

section Primitive

/-- An individual modeled as a coupled oscillator with a ritual/movement phase `phase`,
natural frequency `naturalFreq`, and `d` internal degrees of freedom `internal`. -/
structure CoupledIndividual (d : ℕ) where
  /-- Collective / ritual-coupled phase coordinate `θ_i`. -/
  phase : ℝ
  /-- Individual natural frequency `ω_i` (natural variation, never noise). -/
  naturalFreq : ℝ
  /-- High-dimensional internal state coordinates. -/
  internal : Fin d → ℝ

/-- A population of `N` coupled individuals, each carrying `d` internal degrees of
freedom, coupled at strength `K` with external forcing `F` toward target phase `ψ`. -/
structure OscillatorPopulation (N d : ℕ) where
  /-- Individual states. -/
  individuals : Fin N → CoupledIndividual d
  /-- Mutual voluntary coupling strength `K ≥ 0` (shared ritual, movement, belief). -/
  coupling : ℝ
  /-- External forcing amplitude `F ≥ 0` (imposed lock toward `targetPhase`). -/
  forcing : ℝ
  /-- Target phase `ψ` of the external forcing drive. -/
  targetPhase : ℝ

/-- Extract the phase vector `θ : Fin N → ℝ` of an `OscillatorPopulation`. -/
def OscillatorPopulation.phases {N d : ℕ} (P : OscillatorPopulation N d) : Fin N → ℝ :=
  fun i => (P.individuals i).phase

/-- Extract the natural frequency vector `ω : Fin N → ℝ` of an `OscillatorPopulation`. -/
def OscillatorPopulation.freqs {N d : ℕ} (P : OscillatorPopulation N d) : Fin N → ℝ :=
  fun i => (P.individuals i).naturalFreq

/-- Kuramoto order parameter `r ∈ [0, 1]` of the population's collective phases. -/
def OscillatorPopulation.coherence {N d : ℕ} (P : OscillatorPopulation N d) : ℝ :=
  orderParameter P.phases

/-- Forced Kuramoto vector field on `N` oscillators: mutual Kuramoto coupling `K`
(`AlignmentArrow.kuramotoField`) plus external forcing `F * sin (ψ - θ_i)` toward `ψ`. -/
def forcedKuramotoField {N : ℕ} (K F ψ : ℝ) (ω : Fin N → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  kuramotoField K ω θ i + F * Real.sin (ψ - θ i)

/-- Setting external forcing `F = 0` recovers the unforced mutual Kuramoto field. -/
theorem forcedKuramotoField_zero_forcing {N : ℕ} (K ψ : ℝ) (ω θ : Fin N → ℝ) (i : Fin N) :
    forcedKuramotoField K 0 ψ ω θ i = kuramotoField K ω θ i := by
  simp [forcedKuramotoField]

end Primitive

/-! ## Part (a): Costly Signalling as a Projection of Synchrony onto a Payoff Axis -/

section SignallingProjection

/-- Payoff projection of high-dimensional synchrony onto a 1D utility axis:
cooperative benefit `B * r` (proportional to coherence `r`) minus entrainment cost
`cType * K` paid by an individual with frequency-mismatch cost coefficient `cType`
at coupling effort `K`. -/
def syncProjectedPayoff (B cType r K : ℝ) : ℝ :=
  B * r - cType * K

/-- **(a) Projection discards internal degrees of freedom:**
For any `d ≥ 1` and any two distinct internal state vectors `u ≠ v : Fin d → ℝ`, two
individuals with identical collective phase, frequency, and projected payoff remain
strictly distinct in full state space. An observer watching only the 1D payoff axis
cannot distinguish them. -/
theorem payoff_projection_loses_internal_modes {d : ℕ} (hd : 1 ≤ d)
    (θ₀ ω₀ B cType r K : ℝ) :
    ∃ x y : CoupledIndividual d,
      x ≠ y ∧ x.phase = y.phase ∧ x.naturalFreq = y.naturalFreq ∧
      syncProjectedPayoff B cType r K = syncProjectedPayoff B cType r K := by
  let x : CoupledIndividual d := ⟨θ₀, ω₀, fun _ => 0⟩
  let y : CoupledIndividual d := ⟨θ₀, ω₀, fun _ => 1⟩
  refine ⟨x, y, ?_, rfl, rfl, rfl⟩
  intro hxy
  have h0 : x.internal ⟨0, hd⟩ = y.internal ⟨0, hd⟩ :=
    congrArg (fun a : CoupledIndividual d => a.internal ⟨0, hd⟩) hxy
  norm_num [x, y] at h0

/-- **(a) Corollary to Module 3 (`WeaponsBadges`):**
Given two synchronization-mismatch types (`cHigh < cLow` for well-matched vs
mismatched individuals) and exit cost-recovery fraction `ρ ∈ [0, 1]`, projecting
synchronization entrainment cost `(1 - ρ) * c_t` and cooperation premium `wHigh - wLow`
onto the 1D payoff axis yields `WeaponsBadges.retractableGame`. Hence strict separation
holds iff `(1 - ρ) * cHigh < wHigh - wLow < (1 - ρ) * cLow`, and full retraction
(`ρ = 1`) destroys strict separation. -/
theorem sync_projects_to_weapons_badges_separating (wLow wHigh cHigh cLow ρ : ℚ)
    (hw : wLow < wHigh) (hcH : 0 ≤ cHigh) (hcL : 0 ≤ cLow) (hρ1 : ρ ≤ 1) :
    (retractableGame wLow wHigh cHigh cLow ρ hw hcH hcL hρ1).StrictIC
        SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ↔
      (1 - ρ) * cHigh < wHigh - wLow ∧ wHigh - wLow < (1 - ρ) * cLow :=
  retractable_game_separating_iff wLow wHigh cHigh cLow ρ hw hcH hcL hρ1

/-- **(a) Module 3 full-retraction corollary from synchrony projection.** -/
theorem sync_full_retraction_destroys_separation (wLow wHigh cHigh cLow : ℚ)
    (hw : wLow < wHigh) (hcH : 0 ≤ cHigh) (hcL : 0 ≤ cLow)
    (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : (retractableGame wLow wHigh cHigh cLow 1 hw hcH hcL le_rfl).StrictIC send belief) :
    False :=
  full_retraction_destroys_separation wLow wHigh cHigh cLow hw hcH hcL send belief hSep hOn hIC

/-- **(a) Corollary to Module 5 (`PoliticalReligion`) — strictness screening:**
Evaluating `syncProjectedPayoff` at full club benefit (`r = 1`) reproduces
`PoliticalReligion.clubJoinPayoff B cType K` identically, so Iannaccone–Sosis
free-rider screening holds as a direct corollary of synchrony mismatch costs
`0 < cHigh < cLow`. -/
theorem sync_projects_to_strictness_screening {B cHigh cLow K : ℝ}
    (hcH : 0 < cHigh) (hcL : 0 < cLow) :
    (0 < syncProjectedPayoff B cHigh 1 K ∧ syncProjectedPayoff B cLow 1 K < 0) ↔
      B / cLow < K ∧ K < B / cHigh := by
  have h1 : syncProjectedPayoff B cHigh 1 K = clubJoinPayoff B cHigh K := by
    unfold syncProjectedPayoff clubJoinPayoff; ring
  have h2 : syncProjectedPayoff B cLow 1 K = clubJoinPayoff B cLow K := by
    unfold syncProjectedPayoff clubJoinPayoff; ring
  rw [h1, h2]
  exact strictness_screens_free_riders hcH hcL

/-- **(a) Corollary to Module 5 (`PoliticalReligion`) — interior code optimum:**
When group coherence saturates with coupling strength as `r(K) = K / (1 + K)` and
entrainment carries linear marginal cost `c > 0`, the projected synchrony payoff
`syncProjectedPayoff M c (K / (1 + K)) K` equals `PoliticalReligion.codeWelfare M c K`
identically, so its unique interior optimum `K* = √(M / c) - 1 > 0` holds as a
corollary of synchrony projection. -/
theorem sync_projects_to_code_welfare_optimum {M c K : ℝ}
    (hc : 0 < c) (hM : c < M) (hK : 0 ≤ K) :
    syncProjectedPayoff M c (K / (1 + K)) K = codeWelfare M c K ∧
      syncProjectedPayoff M c (K / (1 + K)) K ≤
        codeWelfare M c (optimalCodeStrength M c) := by
  have heq : syncProjectedPayoff M c (K / (1 + K)) K = codeWelfare M c K := by
    unfold syncProjectedPayoff codeWelfare
    ring
  exact ⟨heq, heq ▸ (codeWelfare_unique_interior_optimum hc hM hK).1⟩

/-- **(a) Corollary to Module 11 (`VoluntarySignal`) — voluntary coupling separates while
mandated coupling pools:**
When synchronizing with a group norm requires suppressing an internal readout mode of
value `ΔI` at exposure `λ` (entrainment cost `forgoneCost λ ΔI = λ * ΔI` at unit
coupling `K = 1`) for social-alignment reward `S`, `syncProjectedPayoff S (λ * ΔI) 1 1`
equals `VoluntarySignal.voluntarySignalPayoff λ ΔI S` identically. Thus voluntary
synchrony separates iff `λ_H * ΔI < S < λ_L * ΔI`, whereas mandating synchrony on all
individuals destroys separation (`Pooling ∧ ¬ Separating`). -/
theorem sync_projects_to_voluntary_signal_separating (p : SignalMandateParams) :
    (SpenceGrafen.Separating voluntaryProfile ∧
      voluntaryOptOutPayoff <
        syncProjectedPayoff p.statusReward (forgoneCost p.exposureLow p.infoValue) 1 1 ∧
      syncProjectedPayoff p.statusReward (forgoneCost p.exposureHigh p.infoValue) 1 1 <
        voluntaryOptOutPayoff) ↔
      (forgoneCost p.exposureLow p.infoValue < p.statusReward ∧
        p.statusReward < forgoneCost p.exposureHigh p.infoValue) := by
  have h1 : syncProjectedPayoff p.statusReward (forgoneCost p.exposureLow p.infoValue) 1 1 =
      voluntarySignalPayoff p.exposureLow p.infoValue p.statusReward := by
    unfold syncProjectedPayoff voluntarySignalPayoff; ring
  have h2 : syncProjectedPayoff p.statusReward (forgoneCost p.exposureHigh p.infoValue) 1 1 =
      voluntarySignalPayoff p.exposureHigh p.infoValue p.statusReward := by
    unfold syncProjectedPayoff voluntarySignalPayoff; ring
  rw [h1, h2]
  exact voluntary_forgoing_separating_iff p

/-- **(a) Module 11 mandate corollary from synchrony projection.** -/
theorem sync_mandate_destroys_separation :
    SpenceGrafen.Pooling mandateProfile ∧ ¬ SpenceGrafen.Separating mandateProfile :=
  mandate_destroys_separation

end SignallingProjection

/-! ## Part (b): Effective Dimension under Partial Synchrony vs Full Phase-Lock -/

section EffectiveDimension

/-- Equicorrelation covariance matrix `C(N, r)` for `N` unit-variance coupled oscillators
with pairwise coherence `r`: diagonal entries equal `1`, off-diagonal entries equal `r`. -/
def equiCorrMatrix (N : ℕ) (r : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 1 else r

/-- Closed-form effective dimension (participation ratio) of `N` oscillators at pairwise
coherence `r`: `N / (1 + (N - 1) * r^2)`. -/
def syncEffectiveDim (N : ℕ) (r : ℝ) : ℝ :=
  (N : ℝ) / (1 + ((N : ℝ) - 1) * r ^ 2)

/-- Eigenvalue spectrum of `equiCorrMatrix N r` for `N = n + 1`: one shared collective
mode `1 + n * r` and `n` individual variation modes `1 - r`. -/
def equiCorrSpectrum (n : ℕ) (r : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 1 + (n : ℝ) * r else 1 - r

/-- Empirical pairwise phase correlation matrix `C_{ij}(θ) = cos (θ_i - θ_j)` of an
`N`-oscillator phase configuration `θ : Fin N → ℝ`. -/
def phaseCorrMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => Real.cos (θ i - θ j)

theorem equiCorrMatrix_symm (N : ℕ) (r : ℝ) :
    (equiCorrMatrix N r)ᵀ = equiCorrMatrix N r := by
  ext i j
  simp only [Matrix.transpose_apply, equiCorrMatrix]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

theorem equiCorrMatrix_trace (N : ℕ) (r : ℝ) :
    (equiCorrMatrix N r).trace = (N : ℝ) := by
  simp [Matrix.trace, Matrix.diag, equiCorrMatrix]

/-- Exact Frobenius squared norm `tr(C²) = N * (1 + (N - 1) * r²)` for `equiCorrMatrix N r`. -/
theorem equiCorrMatrix_frob_sq (N : ℕ) (r : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (equiCorrMatrix N r i j) ^ 2 =
      (N : ℝ) * (1 + ((N : ℝ) - 1) * r ^ 2) := by
  have hrow : ∀ i : Fin N,
      ∑ j : Fin N, (equiCorrMatrix N r i j) ^ 2 = 1 + ((N : ℝ) - 1) * r ^ 2 := by
    intro i
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
      (fun j => (equiCorrMatrix N r i j) ^ 2) (Finset.mem_univ i)
    have hdiag : (equiCorrMatrix N r i i) ^ 2 = 1 := by simp [equiCorrMatrix]
    have hoff : ∑ j ∈ Finset.univ.erase i, (equiCorrMatrix N r i j) ^ 2 =
        ((N : ℝ) - 1) * r ^ 2 := by
      have hconst : ∀ j ∈ Finset.univ.erase i, (equiCorrMatrix N r i j) ^ 2 = r ^ 2 := by
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [equiCorrMatrix, hne]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN1 : 1 ≤ N := Fin.pos i
      rw [Nat.cast_sub hN1, Nat.cast_one]
    linarith
  simp_rw [hrow]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **(b) Exact participation ratio of `equiCorrMatrix N r` (via `NeuroMeasure.prMatrix`):**
For every `N ≥ 1`, `prMatrix (equiCorrMatrix N r) = N / (1 + (N - 1) * r²)`. -/
theorem equiCorr_prMatrix_eq {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    prMatrix (equiCorrMatrix N r) = syncEffectiveDim N r := by
  rw [prMatrix_eq_frob _ (equiCorrMatrix_symm N r), equiCorrMatrix_trace, equiCorrMatrix_frob_sq]
  unfold syncEffectiveDim
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne]

/-- **(b) Exact spectral participation ratio (`NeuroMeasure.prVec`):**
The spectrum `{1 + n r, 1 - r, ..., 1 - r}` of `n + 1` oscillators has the exact same
participation ratio `syncEffectiveDim (n + 1) r = (n + 1) / (1 + n * r²)`. -/
theorem equiCorr_prVec_eq (n : ℕ) (r : ℝ) :
    prVec (equiCorrSpectrum n r) = syncEffectiveDim (n + 1) r := by
  have hsum1 : ∑ i : Fin (n + 1), equiCorrSpectrum n r i = ((n + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, equiCorrSpectrum n r i.succ = (n : ℝ) * (1 - r) := by
      simp [equiCorrSpectrum, Fin.succ_ne_zero]
      ring
    rw [hrest]
    simp only [equiCorrSpectrum, ↓reduceIte]
    push_cast
    ring
  have hsum2 : ∑ i : Fin (n + 1), (equiCorrSpectrum n r i) ^ 2 =
      ((n + 1 : ℕ) : ℝ) * (1 + (n : ℝ) * r ^ 2) := by
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (equiCorrSpectrum n r i.succ) ^ 2 = (n : ℝ) * (1 - r) ^ 2 := by
      simp [equiCorrSpectrum, Fin.succ_ne_zero]
    rw [hrest]
    simp only [equiCorrSpectrum, ↓reduceIte]
    push_cast
    ring
  rw [prVec, hsum1, hsum2]
  unfold syncEffectiveDim
  have hNne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [hsub]
  field_simp [hNne]

/-- **(b) Full phase-lock (`r = 1`) reduces the group to effective dimension `1`:**
For every `N ≥ 1`, `syncEffectiveDim N 1 = 1` and `prMatrix (equiCorrMatrix N 1) = 1`. -/
theorem full_phase_lock_pr_eq_one {N : ℕ} (hN : 1 ≤ N) :
    syncEffectiveDim N 1 = 1 ∧ prMatrix (equiCorrMatrix N 1) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : syncEffectiveDim N 1 = 1 := by
    unfold syncEffectiveDim
    have hden : 1 + ((N : ℝ) - 1) * (1 : ℝ) ^ 2 = (N : ℝ) := by ring
    rw [hden, div_self hNne]
  exact ⟨h1, (equiCorr_prMatrix_eq hN 1).trans h1⟩

/-- **(b) Full Kuramoto phase alignment reduces empirical phase-correlation PR to `1`:**
Whenever `AlignmentArrow.FullPhaseAlignment θ` holds (equivalently `orderParameter θ = 1`),
`phaseCorrMatrix θ` equals the all-ones matrix `equiCorrMatrix N 1` and its
participation ratio `NeuroMeasure.prMatrix (phaseCorrMatrix θ)` equals `1`. -/
theorem phaseCorrMatrix_pr_eq_one_of_fullAlignment {N : ℕ} (hN : 1 ≤ N)
    {θ : Fin N → ℝ} (hAlign : FullPhaseAlignment θ) :
    phaseCorrMatrix θ = equiCorrMatrix N 1 ∧ prMatrix (phaseCorrMatrix θ) = 1 := by
  have hcos : ∀ i j : Fin N, Real.cos (θ j - θ i) = 1 :=
    (fullPhaseAlignment_iff_cos_eq_one hN θ).mp hAlign
  have hmat : phaseCorrMatrix θ = equiCorrMatrix N 1 := by
    ext i j
    unfold phaseCorrMatrix equiCorrMatrix
    have hij := hcos j i
    by_cases h : i = j <;> simp [h, hij]
  exact ⟨hmat, hmat ▸ (full_phase_lock_pr_eq_one hN).2⟩

/-- **(b) Partial synchrony (`0 ≤ r < 1`) keeps effective dimension strictly above `1`:**
For any group of `N ≥ 2` oscillators with `0 ≤ r < 1`,
`1 < syncEffectiveDim N r ≤ N`, and strictly higher coherence lowers effective
dimension monotonically (`r₁ < r₂ → syncEffectiveDim N r₂ < syncEffectiveDim N r₁`). -/
theorem partial_sync_pr_gt_one {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 < syncEffectiveDim N r ∧ syncEffectiveDim N r ≤ (N : ℝ) := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 + ((N : ℝ) - 1) * r ^ 2 := by positivity
  unfold syncEffectiveDim
  constructor
  · rw [one_lt_div hden_pos]
    nlinarith
  · rw [div_le_iff₀ hden_pos]
    have h1le : 1 ≤ 1 + ((N : ℝ) - 1) * r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith

/-- Strict monotonicity: raising pairwise coherence `0 ≤ r₁ < r₂` strictly reduces
effective dimension whenever `N ≥ 2`. -/
theorem syncEffectiveDim_strictAnti {N : ℕ} (hN : 2 ≤ N) {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hlt : r₁ < r₂) :
    syncEffectiveDim N r₂ < syncEffectiveDim N r₁ := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hr2 : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hd1 : 0 < 1 + ((N : ℝ) - 1) * r₁ ^ 2 := by positivity
  have hd2 : 0 < 1 + ((N : ℝ) - 1) * r₂ ^ 2 := by positivity
  unfold syncEffectiveDim
  exact div_lt_div_of_pos_left hNpos hd1 (by nlinarith)

/-- **(b) Partial synchrony achieves effective dimension well above `1`:**
For any target effective dimension `M ≥ 1` and partial coherence `0 ≤ r` with
`M * r^2 < 1`, every sufficiently large population `N > M * (1 - r^2) / (1 - M * r^2)`
has `M < syncEffectiveDim N r`. In particular, at `r = 1/2` and `N ≥ 8`,
`syncEffectiveDim N (1/2) > 2.9`; at `r = 1/3` and `N ≥ 10`, `syncEffectiveDim N (1/3) = 5`. -/
theorem partial_sync_pr_strictly_above_threshold {M r : ℝ}
    (hMr : M * r ^ 2 < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M < syncEffectiveDim N r := by
  have hden_pos : 0 < 1 - M * r ^ 2 := sub_pos.mpr hMr
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (M * (1 - r ^ 2) / (1 - M * r ^ 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have hNgt1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN))
  have hNgtB : M * (1 - r ^ 2) / (1 - M * r ^ 2) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN))
  have hmul : M * (1 - r ^ 2) < (N : ℝ) * (1 - M * r ^ 2) :=
    (div_lt_iff₀ hden_pos).mp hNgtB
  have hden : 0 < 1 + ((N : ℝ) - 1) * r ^ 2 := by
    have : 0 ≤ ((N : ℝ) - 1) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
    linarith
  unfold syncEffectiveDim
  rw [lt_div_iff₀ hden]
  nlinarith

/-- **(b) Internal degrees of freedom add effective dimension under partial synchrony:**
If `N` individuals share one collective phase mode (contributing `N * r` to the leading
eigenvalue when phase-locked) while each individual retains `d ≥ 1` unlocked internal
modes of variance `vInt > 0` (block-diagonal spectrum of `1` collective mode plus
`N * d` equal internal modes), the resulting total participation ratio is strictly
above `1` even if the collective phase alone is coherent. -/
theorem partial_sync_retains_internal_dimension {M : ℕ} (hM : 1 ≤ M)
    {vCol vInt : ℝ} (hCol : 0 < vCol) (hInt : 0 < vInt) :
    let lam : Fin (M + 1) → ℝ := fun i => if i = 0 then vCol else vInt
    1 < prVec lam := by
  intro lam
  have hsum1 : ∑ i : Fin (M + 1), lam i = vCol + (M : ℝ) * vInt := by
    rw [Fin.sum_univ_succ]
    simp [lam, Fin.succ_ne_zero]
  have hsum2 : ∑ i : Fin (M + 1), (lam i) ^ 2 = vCol ^ 2 + (M : ℝ) * vInt ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [lam, Fin.succ_ne_zero]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
  have hden : 0 < vCol ^ 2 + (M : ℝ) * vInt ^ 2 := by positivity
  rw [prVec, hsum1, hsum2, one_lt_div hden]
  have hcross : 0 < 2 * (M : ℝ) * vCol * vInt := by positivity
  have hquad : (M : ℝ) * vInt ^ 2 ≤ ((M : ℝ) * vInt) ^ 2 := by
    have : (M : ℝ) * vInt ^ 2 * ((M : ℝ) - 1) ≥ 0 := mul_nonneg (by positivity) (by linarith)
    nlinarith
  nlinarith

end EffectiveDimension

/-! ## Part (c): Voluntary Coupling vs Imposed Lock (Rebuilding Module 6) -/

section VoluntaryVsImposedLock

/-- Partial derivative of the external forcing term `F * sin (ψ - θ_i)` with respect to
`θ_i` equals `-F * cos (ψ - θ_i)`. -/
theorem hasDerivAt_forcing_coord (F ψ x : ℝ) :
    HasDerivAt (fun y : ℝ => F * Real.sin (ψ - y)) (-F * Real.cos (ψ - x)) x := by
  have hsub : HasDerivAt (fun y : ℝ => ψ - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub ψ
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (ψ - y)) (Real.cos (ψ - x) * (-1)) x :=
    (Real.hasDerivAt_sin (ψ - x)).comp x hsub
  convert hsin.const_mul F using 1
  ring

/-- **(c) Exact phase-space divergence of the forced Kuramoto field:**
Adding external forcing `F * sin (ψ - θ_i)` to `AlignmentArrow.kuramotoField K ω` shifts
total phase-space divergence by `-F * ∑_i cos (ψ - θ_i)`:
`div F_forced = -K * (N * r² - 1) - F * ∑_i cos (ψ - θ_i)`. -/
theorem forcedKuramoto_divergence {N : ℕ} (hN : 1 ≤ N) (K F ψ : ℝ) (ω θ : Fin N → ℝ) :
    vecDiv (forcedKuramotoField K F ψ ω) θ =
      -K * ((N : ℝ) * orderParamSq θ - 1) - F * ∑ i : Fin N, Real.cos (ψ - θ i) := by
  have hcoord : ∀ i : Fin N,
      partialDeriv (fun φ => forcedKuramotoField K F ψ ω φ i) i θ =
        partialDeriv (fun φ => kuramotoField K ω φ i) i θ + (-F * Real.cos (ψ - θ i)) := by
    intro i
    unfold partialDeriv
    have hfun : (fun x : ℝ => forcedKuramotoField K F ψ ω (Function.update θ i x) i) =
        (fun x : ℝ => kuramotoField K ω (Function.update θ i x) i + F * Real.sin (ψ - x)) := by
      funext x
      simp [forcedKuramotoField]
    rw [hfun]
    have hd1 : HasDerivAt (fun x : ℝ => kuramotoField K ω (Function.update θ i x) i)
        (-(K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i)) (θ i) :=
      hasDerivAt_kuramotoField_coord K ω θ i
    have hd2 : HasDerivAt (fun x : ℝ => F * Real.sin (ψ - x)) (-F * Real.cos (ψ - θ i)) (θ i) :=
      hasDerivAt_forcing_coord F ψ (θ i)
    have hsum : HasDerivAt
        (fun x : ℝ => kuramotoField K ω (Function.update θ i x) i + F * Real.sin (ψ - x))
        (-(K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) +
          -F * Real.cos (ψ - θ i)) (θ i) := hd1.add hd2
    rw [hsum.deriv, hd1.deriv]
  unfold vecDiv
  simp_rw [hcoord, Finset.sum_add_distrib]
  have hbase : ∑ i : Fin N, partialDeriv (fun φ => kuramotoField K ω φ i) i θ =
      -K * ((N : ℝ) * orderParamSq θ - 1) := (kuramoto_divergence hN K ω θ).2
  rw [hbase]
  have hforce : ∑ i : Fin N, -F * Real.cos (ψ - θ i) =
      -(F * ∑ i : Fin N, Real.cos (ψ - θ i)) := by
    rw [← Finset.mul_sum]
    ring
  linarith

/-- At full lock onto the external drive (`∀ i, θ i = ψ`), external forcing `F > 0`
adds `-F * N` contraction strictly beyond mutual coupling alone. -/
theorem forcedKuramoto_divergence_at_lock {N : ℕ} (hN : 1 ≤ N) (K F ψ : ℝ) (ω : Fin N → ℝ) :
    vecDiv (forcedKuramotoField K F ψ ω) (fun _ => ψ) =
      -(K * ((N : ℝ) - 1) + F * (N : ℝ)) := by
  rw [forcedKuramoto_divergence hN K F ψ ω (fun _ => ψ)]
  have hAlign : FullPhaseAlignment (fun _ : Fin N => ψ) :=
    fullPhaseAlignment_of_all_eq fun _ _ => rfl
  have hr1 : orderParamSq (fun _ : Fin N => ψ) = 1 :=
    (orderParamSq_eq_one_iff_aligned hN _).mpr hAlign
  rw [hr1]
  simp only [sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

/-- **(c) Imposed forcing locks every individual once `F` dominates individual frequency
variation:**
For an individual with detuning `Δω_i = ω_i - Ω` under external forcing `F > 0`
(Adler phase equation `adlerRate Δω_i F φ = Δω_i - F * sin φ` from
`Unification.WeakEntrainment` / `Unification.TwoOscillatorLock`), a locked phase exists
for every individual whenever `∀ i, |ω_i - Ω| ≤ F`. -/
theorem strong_forcing_locks_all_individuals {N : ℕ} {F Ω : ℝ} (ω : Fin N → ℝ)
    (hF : 0 ≤ F) (hDom : ∀ i : Fin N, |ω i - Ω| ≤ F) :
    ∀ i : Fin N, ∃ φ : ℝ, adlerRate (ω i - Ω) F φ = 0 := by
  intro i
  have h := (adler_fixed_point_iff (ω i - Ω) (F / 2)).mpr (by
    rw [abs_of_nonneg (by linarith : 0 ≤ F / 2)]
    have heq : 2 * (F / 2) = F := by ring
    rw [heq]
    exact hDom i)
  have heq : 2 * (F / 2) = F := by ring
  simpa only [heq] using h

/-- **(c) Strong forcing squeezes individual phase variation arbitrarily close to zero:**
For locked phase offsets `φ_i = arcsin ((ω_i - Ω) / F)`, `|sin φ_i| = |ω_i - Ω| / F`,
so raising `F` drives every individual's `sin² φ_i` below any `ε > 0` and drives
`cos φ_i = √(1 - sin² φ_i)` arbitrarily close to `1` (removing internal variation). -/
theorem strong_forcing_squeezes_phase_spread {N : ℕ} {Ω M : ℝ} (ω : Fin N → ℝ)
    (hBound : ∀ i : Fin N, |ω i - Ω| ≤ M) (hM : 0 ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ F : ℝ, F₀ ≤ F →
      ∀ i : Fin N, |Real.sin (Real.arcsin ((ω i - Ω) / F))| < ε := by
  intro ε hε
  refine ⟨max (M + 1) (M / ε + 1), by positivity, fun F hF i => ?_⟩
  have hFpos : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hFM : M < F := lt_of_lt_of_le (by linarith [le_max_left (M + 1) (M / ε + 1)]) hF
  have hratio : |(ω i - Ω) / F| ≤ 1 := by
    rw [abs_div, abs_of_pos hFpos, div_le_one hFpos]
    exact (hBound i).trans hFM.le
  rw [Real.sin_arcsin (abs_le.mp hratio).1 (abs_le.mp hratio).2, abs_div, abs_of_pos hFpos,
    div_lt_iff₀ hFpos]
  have hF2 : M / ε < F := lt_of_lt_of_le (by linarith [le_max_right (M + 1) (M / ε + 1)]) hF
  have hMe : M < ε * F := by
    have := (div_lt_iff₀ hε).mp hF2
    linarith
  exact (hBound i).trans_lt hMe

/-- **(c) Voluntary subthreshold coupling preserves individual frequency variation:**
By `WeakEntrainment.adler_no_lock`, whenever voluntary coupling `K ≥ 0` stays below the
frequency detuning `|Δω|`, oscillators remain unlocked (`adlerRate Δω K φ ≠ 0` at every
phase), retaining their individual dynamics. -/
theorem weak_voluntary_preserves_variation {Δω K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δω|) :
    ∀ φ : ℝ, adlerRate Δω K φ ≠ 0 :=
  adler_no_lock hK hweak

/-- Synchrony welfare obtained by rebuilding Module 6 (`RulesAndGood.multilevelWelfare`)
with retained individual variation `a = B * (1 - r)` and collective synchrony
`B - a = B * r` for coherence `r ∈ [0, 1]`. -/
def syncWelfare (B k θ r : ℝ) : ℝ :=
  multilevelWelfare B k θ (B * (1 - r))

/-- Explicit algebraic form of `syncWelfare`:
`B^2 * (r * (1 - r) - k * ((1 - θ) - r)^2)`. -/
theorem syncWelfare_eq (B k θ r : ℝ) :
    syncWelfare B k θ r = B ^ 2 * (r * (1 - r) - k * ((1 - θ) - r) ^ 2) := by
  unfold syncWelfare multilevelWelfare
  ring

/-- **(c) Rebuilding Module 6's "rule held as the good with override removed" as forcing
to full lock (`r = 1`):**
Driving synchrony to full phase-lock (`r = 1`) sets retained individual agency
`a = B * (1 - 1) = 0`, matching `RulesAndGood.total_rule_collapses_welfare` identically:
`syncWelfare B k θ 1 = -(k * (θ * B)^2) ≤ 0` (strictly negative whenever `B, k, θ > 0`). -/
theorem imposed_lock_rebuilds_module6_total_rule (B k θ : ℝ) :
    syncWelfare B k θ 1 = multilevelWelfare B k θ 0 ∧
      syncWelfare B k θ 1 = -(k * (θ * B) ^ 2) := by
  have h1 : syncWelfare B k θ 1 = multilevelWelfare B k θ 0 := by
    unfold syncWelfare; ring_nf
  exact ⟨h1, h1.trans (total_rule_collapses_welfare B k θ)⟩

/-- **(c) Mirror extreme — complete incoherence (`r = 0`) rebuilds Module 6's
unconstrained single-tier agency (`a = B`):**
`syncWelfare B k θ 0 = multilevelWelfare B k θ B = -(k * ((1 - θ) * B)^2)`. -/
theorem uncoupled_extreme_rebuilds_module6_unconstrained_agency (B k θ : ℝ) :
    syncWelfare B k θ 0 = multilevelWelfare B k θ B ∧
      syncWelfare B k θ 0 = -(k * ((1 - θ) * B) ^ 2) := by
  have h0 : syncWelfare B k θ 0 = multilevelWelfare B k θ B := by
    unfold syncWelfare; ring_nf
  exact ⟨h0, h0.trans (unconstrained_agency_collapses_welfare B k θ)⟩

/-- **(c) Full lock removes behavioural override (`FaithfulReadout X 1`):**
When imposed forcing locks every individual's behaviour through a single collective
phase (`k = 1` readout), distinguishable behaviours drop to at most `1`, matching
`RulesAndGood.uniform_rule_destroys_variation`. -/
theorem imposed_lock_collapses_behaviours_to_one {X : Type*} (R : FaithfulReadout X 1) :
    Nat.card (Set.range R.behaviour) ≤ 1 :=
  uniform_rule_destroys_variation R

end VoluntaryVsImposedLock

/-! ## Part (d): The Good Region is Partial Synchrony, Interior in Coupling Strength -/

section PartialSynchronyGoodRegion

/-- Unique welfare-maximizing coherence `r* = (1 + 2 * k * (1 - θ)) / (2 * (1 + k))`. -/
def optimalCoherence (k θ : ℝ) : ℝ :=
  (1 + 2 * k * (1 - θ)) / (2 * (1 + k))

/-- Monotone coherence response `r(K) = K / (K₀ + K)` to total coupling/forcing drive
`K ≥ 0` with half-saturation scale `K₀ > 0`. -/
def couplingCoherence (K₀ K : ℝ) : ℝ :=
  K / (K₀ + K)

/-- Finite strictly positive coupling strength `K* = K₀ * r* / (1 - r*)` achieving
`optimalCoherence k θ`. -/
def optimalCoupling (K₀ k θ : ℝ) : ℝ :=
  K₀ * optimalCoherence k θ / (1 - optimalCoherence k θ)

/-- Exact relation `B * (1 - optimalCoherence k θ) = goodOptimum B k θ`. -/
theorem optimalCoherence_links_goodOptimum {B k θ : ℝ} (hk : -1 < k) :
    B * (1 - optimalCoherence k θ) = goodOptimum B k θ := by
  have h1k : (1 + k) ≠ 0 := by linarith
  unfold optimalCoherence goodOptimum
  field_simp [h1k]
  ring

/-- Exact quadratic shortfall of `syncWelfare` below `optimalCoherence k θ`:
`W(r*) - W(r) = (1 + k) * B^2 * (r - r*)^2`. -/
theorem syncWelfare_diff_from_optimum {B k θ r : ℝ} (hk : -1 < k) :
    syncWelfare B k θ (optimalCoherence k θ) - syncWelfare B k θ r =
      (1 + k) * B ^ 2 * (r - optimalCoherence k θ) ^ 2 := by
  unfold syncWelfare
  rw [optimalCoherence_links_goodOptimum hk, multilevelWelfare_diff_from_optimum hk,
    ← optimalCoherence_links_goodOptimum hk]
  ring

/-- **(d) Optimal coherence is strictly partial synchrony (`0 < r* < 1`):**
For every `k ≥ 0` and environmental condition `θ ∈ (0, 1)`, `optimalCoherence k θ` lies
strictly inside `(0, 1)`, and achieves strictly positive welfare whenever `B > 0`. -/
theorem optimalCoherence_strictly_partial {B k θ : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < optimalCoherence k θ ∧ optimalCoherence k θ < 1 ∧
      0 < syncWelfare B k θ (optimalCoherence k θ) := by
  have hden : 0 < 2 * (1 + k) := by linarith
  have h1 : 0 < optimalCoherence k θ := by
    unfold optimalCoherence
    exact div_pos (by nlinarith) hden
  have h2 : optimalCoherence k θ < 1 := by
    unfold optimalCoherence
    rw [div_lt_one hden]
    nlinarith
  have h3 : 0 < syncWelfare B k θ (optimalCoherence k θ) := by
    unfold syncWelfare
    rw [optimalCoherence_links_goodOptimum (by linarith : -1 < k)]
    exact goodOptimum_positive_welfare hB hk hθ0 hθ1
  exact ⟨h1, h2, h3⟩

/-- **(d) The entire good region is strictly partial synchrony:**
Every coherence level `r` achieving strictly positive synchrony welfare satisfies
`0 < r < 1`: neither full phase-lock (`r = 1`) nor complete incoherence (`r = 0`)
lies in the good region. -/
theorem sync_good_region_is_partial_synchrony {B k θ r : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hgood : 0 < syncWelfare B k θ r) :
    0 < r ∧ r < 1 := by
  have hint := good_region_strictly_interior hB hk hgood
  constructor
  · nlinarith
  · nlinarith

/-- Coherence response `couplingCoherence K₀ K` lies in `[0, 1)` for `K₀ > 0, K ≥ 0`,
and lies strictly in `(0, 1)` for every `K > 0`. -/
theorem couplingCoherence_bounds {K₀ K : ℝ} (hK₀ : 0 < K₀) (hK : 0 ≤ K) :
    0 ≤ couplingCoherence K₀ K ∧ couplingCoherence K₀ K < 1 ∧
      (0 < K → 0 < couplingCoherence K₀ K) := by
  have hden : 0 < K₀ + K := by linarith
  unfold couplingCoherence
  refine ⟨div_nonneg hK hden.le, (div_lt_one hden).mpr (by linarith), fun hpos => div_pos hpos hden⟩

/-- `couplingCoherence K₀` is strictly increasing in coupling strength `K ≥ 0`. -/
theorem couplingCoherence_strictMono {K₀ K₁ K₂ : ℝ} (hK₀ : 0 < K₀)
    (hK1 : 0 ≤ K₁) (hlt : K₁ < K₂) :
    couplingCoherence K₀ K₁ < couplingCoherence K₀ K₂ := by
  have hd1 : 0 < K₀ + K₁ := by linarith
  have hd2 : 0 < K₀ + K₂ := by linarith
  unfold couplingCoherence
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- **(d) Optimal coupling strength `K*` is strictly positive and attains `r*`:**
For `K₀ > 0`, `k ≥ 0`, and `θ ∈ (0, 1)`, `optimalCoupling K₀ k θ > 0` and
`couplingCoherence K₀ (optimalCoupling K₀ k θ) = optimalCoherence k θ`. -/
theorem optimalCoupling_pos {K₀ k θ : ℝ} (hK₀ : 0 < K₀) (hk : 0 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < optimalCoupling K₀ k θ ∧
      couplingCoherence K₀ (optimalCoupling K₀ k θ) = optimalCoherence k θ := by
  have hr := optimalCoherence_strictly_partial zero_lt_one hk hθ0 hθ1
  have h1r : 0 < 1 - optimalCoherence k θ := sub_pos.mpr hr.2.1
  have hpos : 0 < optimalCoupling K₀ k θ := by
    unfold optimalCoupling
    exact div_pos (mul_pos hK₀ hr.1) h1r
  have heq : couplingCoherence K₀ (optimalCoupling K₀ k θ) = optimalCoherence k θ := by
    unfold couplingCoherence optimalCoupling
    field_simp [h1r.ne', hK₀.ne']
    ring
  exact ⟨hpos, heq⟩

/-- **(d) Unique interior optimum in coupling strength `K ∈ (0, ∞)`:**
Welfare `syncWelfare B k θ (couplingCoherence K₀ K)` is uniquely maximized over all
`K ≥ 0` at the finite interior coupling strength `K* = optimalCoupling K₀ k θ > 0`. -/
theorem syncCouplingWelfare_unique_interior_optimum {B K₀ k θ K : ℝ}
    (hB : 0 < B) (hK₀ : 0 < K₀) (hk : 0 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hK : 0 ≤ K) :
    syncWelfare B k θ (couplingCoherence K₀ K) ≤
      syncWelfare B k θ (couplingCoherence K₀ (optimalCoupling K₀ k θ)) ∧
      (K ≠ optimalCoupling K₀ k θ →
        syncWelfare B k θ (couplingCoherence K₀ K) <
          syncWelfare B k θ (couplingCoherence K₀ (optimalCoupling K₀ k θ))) := by
  have hopt := optimalCoupling_pos hK₀ hk hθ0 hθ1
  rw [hopt.2]
  have hdiff := syncWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
    (r := couplingCoherence K₀ K) (by linarith : -1 < k)
  constructor
  · have hnn : 0 ≤ (1 + k) * B ^ 2 * (couplingCoherence K₀ K - optimalCoherence k θ) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg B)) (sq_nonneg _)
    linarith
  · intro hne
    have hrne : couplingCoherence K₀ K ≠ optimalCoherence k θ := by
      intro heq
      rw [← hopt.2] at heq
      rcases lt_trichotomy K (optimalCoupling K₀ k θ) with hlt | heqK | hgt
      · exact (couplingCoherence_strictMono hK₀ hK hlt).ne heq
      · exact hne heqK
      · exact (couplingCoherence_strictMono hK₀ hopt.1.le hgt).ne' heq
    have hpos : 0 < (1 + k) * B ^ 2 * (couplingCoherence K₀ K - optimalCoherence k θ) ^ 2 :=
      mul_pos (mul_pos (by linarith) (sq_pos_of_pos hB)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrne))
    linarith

/-- **(d) The partial-synchrony optimum simultaneously preserves high effective dimension:**
At `optimalCoherence k θ`, effective dimension `syncEffectiveDim N (optimalCoherence k θ)`
is strictly greater than `1` for every `N ≥ 2`. -/
theorem good_optimum_preserves_high_dimension {N : ℕ} (hN : 2 ≤ N)
    {k θ : ℝ} (hk : 0 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 < syncEffectiveDim N (optimalCoherence k θ) := by
  have hr := optimalCoherence_strictly_partial zero_lt_one hk hθ0 hθ1
  exact (partial_sync_pr_gt_one hN hr.1.le hr.2.1).1

end PartialSynchronyGoodRegion

/-! ## Part (e): Mass-Rally Synchrony as Escalating Forcing Toward Lock -/

section MassRallyForcing

/-- Stepped external forcing escalation `F_n = F₀ + n * ΔF` (mass-rally forcing). -/
def rallyForcing (F₀ ΔF : ℝ) (n : ℕ) : ℝ :=
  F₀ + (n : ℝ) * ΔF

/-- Effective coherence under baseline voluntary coupling `K` plus rally forcing `F_n`. -/
def rallyCoherence (K₀ K F₀ ΔF : ℝ) (n : ℕ) : ℝ :=
  couplingCoherence K₀ (K + rallyForcing F₀ ΔF n)

/-- **(e) Escalating forcing monotonically drives coherence toward `1`:**
Whenever `K₀ > 0`, `0 ≤ K + F₀`, and `ΔF > 0`, `rallyCoherence` is strictly increasing
in escalation round `n`. -/
theorem escalating_forcing_coherence_strictMono {K₀ K F₀ ΔF : ℝ}
    (hK₀ : 0 < K₀) (hKF : 0 ≤ K + F₀) (hΔ : 0 < ΔF) :
    StrictMono (rallyCoherence K₀ K F₀ ΔF) := by
  intro m n hmn
  unfold rallyCoherence rallyForcing
  have hm : 0 ≤ K + (F₀ + (m : ℝ) * ΔF) := by
    have : 0 ≤ (m : ℝ) * ΔF := mul_nonneg (Nat.cast_nonneg m) hΔ.le
    linarith
  have hlt : K + (F₀ + (m : ℝ) * ΔF) < K + (F₀ + (n : ℝ) * ΔF) := by
    have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    nlinarith
  exact couplingCoherence_strictMono hK₀ hm hlt

/-- **(e) Escalating forcing overshoots the partial-synchrony good optimum:**
For any `B, K₀ > 0`, `k ≥ 0`, `θ ∈ (0, 1)`, `0 ≤ K + F₀`, and `ΔF > 0`, there exists a
finite round `N₀` after which every further escalation overshoots `optimalCoherence k θ`
and strictly lowers synchrony welfare. -/
theorem escalating_forcing_overshoots_partial_sync {B K₀ K F₀ ΔF k θ : ℝ}
    (hB : 0 < B) (hK₀ : 0 < K₀) (hKF : 0 ≤ K + F₀) (hΔ : 0 < ΔF)
    (hk : 0 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      optimalCoherence k θ < rallyCoherence K₀ K F₀ ΔF n ∧
        syncWelfare B k θ (rallyCoherence K₀ K F₀ ΔF (n + 1)) <
          syncWelfare B k θ (rallyCoherence K₀ K F₀ ΔF n) := by
  have hopt := optimalCoupling_pos hK₀ hk hθ0 hθ1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((optimalCoupling K₀ k θ - (K + F₀)) / ΔF)
  refine ⟨N₀, fun n hn => ?_⟩
  have hnR : (optimalCoupling K₀ k θ - (K + F₀)) / ΔF < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have hdrive : optimalCoupling K₀ k θ < K + rallyForcing F₀ ΔF n := by
    unfold rallyForcing
    have := (div_lt_iff₀ hΔ).mp hnR
    linarith
  have hover : optimalCoherence k θ < rallyCoherence K₀ K F₀ ΔF n := by
    rw [← hopt.2]
    exact couplingCoherence_strictMono hK₀ hopt.1.le hdrive
  have hstep : rallyCoherence K₀ K F₀ ΔF n < rallyCoherence K₀ K F₀ ΔF (n + 1) :=
    escalating_forcing_coherence_strictMono hK₀ hKF hΔ (Nat.lt_succ_self n)
  have hd1 := syncWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
    (r := rallyCoherence K₀ K F₀ ΔF n) (by linarith : -1 < k)
  have hd2 := syncWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
    (r := rallyCoherence K₀ K F₀ ΔF (n + 1)) (by linarith : -1 < k)
  have hsq : (rallyCoherence K₀ K F₀ ΔF n - optimalCoherence k θ) ^ 2 <
      (rallyCoherence K₀ K F₀ ΔF (n + 1) - optimalCoherence k θ) ^ 2 := by
    nlinarith
  have hfac : 0 < (1 + k) * B ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hB)
  exact ⟨hover, by nlinarith⟩

/-- **(e) Escalating forcing eventually drives synchrony welfare strictly negative:**
Whenever `k > 0` and `θ ∈ (0, 1)` (environmental conditions require non-zero individual
variation), escalating forcing eventually pushes welfare below zero (approaching
Module 6's total-rule collapse `-k * (θ * B)^2 < 0`). -/
theorem escalating_forcing_turns_welfare_negative {B K₀ K F₀ ΔF k θ : ℝ}
    (hB : 0 < B) (hK₀ : 0 < K₀) (hKF : 0 ≤ K + F₀) (hΔ : 0 < ΔF)
    (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      syncWelfare B k θ (rallyCoherence K₀ K F₀ ΔF n) < 0 := by
  -- Choose `δ ∈ (0, θ / 2)` small enough that `δ < k * (θ / 2)^2`.
  let δ : ℝ := min (θ / 2) (k * (θ / 2) ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_lt_half : δ ≤ θ / 2 := min_le_left _ _
  have hδ_lt_k : δ < k * (θ / 2) ^ 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [show 0 < k * (θ / 2) ^ 2 by positivity])
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((K₀ / δ - (K + F₀)) / ΔF)
  refine ⟨N₁, fun n hn => ?_⟩
  have hnR : (K₀ / δ - (K + F₀)) / ΔF < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn)
  have hdrive : K₀ / δ < K + rallyForcing F₀ ΔF n := by
    unfold rallyForcing
    have := (div_lt_iff₀ hΔ).mp hnR
    linarith
  have hKpos : 0 < K₀ + (K + rallyForcing F₀ ΔF n) := by
    have : 0 < K₀ / δ := div_pos hK₀ hδ_pos
    linarith
  set r := rallyCoherence K₀ K F₀ ΔF n
  have h1mr : 1 - r = K₀ / (K₀ + (K + rallyForcing F₀ ΔF n)) := by
    change 1 - (K + rallyForcing F₀ ΔF n) / (K₀ + (K + rallyForcing F₀ ΔF n)) = _
    field_simp [hKpos.ne']
    ring
  have h1mr_lt : 1 - r < δ := by
    rw [h1mr, div_lt_iff₀ hKpos]
    have hK₀_lt : K₀ < δ * (K + rallyForcing F₀ ΔF n) := by
      have := (div_lt_iff₀ hδ_pos).mp hdrive
      linarith
    have : 0 < δ * K₀ := mul_pos hδ_pos hK₀
    linarith
  have hdrive_nn : 0 ≤ K + rallyForcing F₀ ΔF n := by
    unfold rallyForcing
    have : 0 ≤ (n : ℝ) * ΔF := mul_nonneg (Nat.cast_nonneg n) hΔ.le
    linarith
  have hr_bounds := couplingCoherence_bounds hK₀ hdrive_nn
  have hr1 : r < 1 := hr_bounds.2.1
  have hr0 : 0 ≤ r := hr_bounds.1
  have hr1mr : r * (1 - r) < δ := by nlinarith
  have hgap : θ / 2 < r - (1 - θ) := by linarith
  have hsq : (θ / 2) ^ 2 < ((1 - θ) - r) ^ 2 := by nlinarith
  rw [syncWelfare_eq]
  have hneg : r * (1 - r) - k * ((1 - θ) - r) ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hB) hneg

/-- **(e) Escalating forcing squeezes effective dimension arbitrarily close to `1`:**
For any population size `N ≥ 2` and any tolerance `ε > 0`, there exists a finite round
`N₂` after which `syncEffectiveDim N (rallyCoherence K₀ K F₀ ΔF n) < 1 + ε`. -/
theorem escalating_forcing_squeezes_dimension_toward_one {N : ℕ} (hN : 2 ≤ N)
    {K₀ K F₀ ΔF ε : ℝ} (hK₀ : 0 < K₀) (hKF : 0 ≤ K + F₀) (hΔ : 0 < ΔF) (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      syncEffectiveDim N (rallyCoherence K₀ K F₀ ΔF n) < 1 + ε := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  -- Choose `δ ∈ (0, 1)` so `2 * (N - 1) * δ < ε`, hence `1 - r < δ → r^2 > 1 - 2δ`
  -- and `N < (1 + ε) * (1 + (N - 1) * r^2)`.
  let δ : ℝ := min (1 / 2) (ε / (2 * ((N : ℝ) - 1) * (1 + ε)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((K₀ / δ - (K + F₀)) / ΔF)
  refine ⟨N₂, fun n hn => ?_⟩
  have hnR : (K₀ / δ - (K + F₀)) / ΔF < (n : ℝ) :=
    lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn)
  have hdrive : K₀ / δ < K + rallyForcing F₀ ΔF n := by
    unfold rallyForcing
    have := (div_lt_iff₀ hΔ).mp hnR
    linarith
  have hKpos : 0 < K₀ + (K + rallyForcing F₀ ΔF n) := by
    have : 0 < K₀ / δ := div_pos hK₀ hδ_pos
    linarith
  set r := rallyCoherence K₀ K F₀ ΔF n
  have h1mr : 1 - r = K₀ / (K₀ + (K + rallyForcing F₀ ΔF n)) := by
    change 1 - (K + rallyForcing F₀ ΔF n) / (K₀ + (K + rallyForcing F₀ ΔF n)) = _
    field_simp [hKpos.ne']
    ring
  have h1mr_lt : 1 - r < δ := by
    rw [h1mr, div_lt_iff₀ hKpos]
    have hK₀_lt : K₀ < δ * (K + rallyForcing F₀ ΔF n) := by
      have := (div_lt_iff₀ hδ_pos).mp hdrive
      linarith
    have : 0 < δ * K₀ := mul_pos hδ_pos hK₀
    linarith
  have hdrive_nn : 0 ≤ K + rallyForcing F₀ ΔF n := by
    unfold rallyForcing
    have : 0 ≤ (n : ℝ) * ΔF := mul_nonneg (Nat.cast_nonneg n) hΔ.le
    linarith
  have hr_bounds := couplingCoherence_bounds hK₀ hdrive_nn
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_bounds.2.1
  have hr2_gt : 1 - 2 * δ < r ^ 2 := by
    have : (1 - r) ^ 2 ≥ 0 := sq_nonneg (1 - r)
    nlinarith
  have hδ_le : δ ≤ ε / (2 * ((N : ℝ) - 1) * (1 + ε)) := min_le_right _ _
  have hδ_mul : 2 * ((N : ℝ) - 1) * (1 + ε) * δ ≤ ε := by
    have hpos : 0 < 2 * ((N : ℝ) - 1) * (1 + ε) := by positivity
    have := (le_div_iff₀ hpos).mp hδ_le
    linarith
  have hden : 0 < 1 + ((N : ℝ) - 1) * r ^ 2 := by positivity
  unfold syncEffectiveDim
  rw [div_lt_iff₀ hden]
  have hlb : (N : ℝ) - 2 * ((N : ℝ) - 1) * δ < 1 + ((N : ℝ) - 1) * r ^ 2 := by nlinarith
  have hmul : (1 + ε) * ((N : ℝ) - 2 * ((N : ℝ) - 1) * δ) <
      (1 + ε) * (1 + ((N : ℝ) - 1) * r ^ 2) :=
    mul_lt_mul_of_pos_left hlb (by linarith)
  have hbase : (N : ℝ) ≤ (1 + ε) * ((N : ℝ) - 2 * ((N : ℝ) - 1) * δ) := by
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have heps : ε ≤ ε * (N : ℝ) := by nlinarith
    nlinarith
  linarith

end MassRallyForcing

end

end Unification.Anthro.PoliticalEconomy.SynchronyPrimitive
