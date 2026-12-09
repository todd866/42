/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Culture.Ratchet

/-!
# Language as a code with a population threshold

A vocabulary is a code: each item is a convention pairing a signal with a meaning. A shared
vocabulary covering every meaning is a signalling system in the sense of Lewis (1969,
*Convention: A Philosophical Study*, Harvard University Press). The Lewis-game results
(signalling systems are exactly the strict equilibria) are in `Signalling.Games.Lewis`, which
is on the `cooperation` and `games` branches, not on this branch's line; the communicative
payoff is restated here so this module stands alone.

## Model (DEFINITION)

* `K` meanings, uniform prior. A community shares the items `H ⊆ {0, …, K-1}`: on a meaning in
  `H` speaker and hearer use the shared convention and communication succeeds; otherwise it
  fails. The expected Lewis payoff is `commPayoff H = |H| / K`.
* Each item is learned by a child from each of `n` speakers with fidelity `ρ ∈ (0, 1)`
  independently, so it is retained with probability `r(n) = 1 - (1 - ρ)^n`
  (`Anthro.Culture.Ratchet.retention`).
* New items are coined from held ones (compounding, derivation, metaphor) at rate `λ ∈ (0, 1)`
  per held item. The expected vocabulary follows `x_{t+1} = (r(n) + λ) x_t`, below `K`
  (Model B of `Anthro.Culture.Ratchet`).

## Main results

* `commPayoff_eq` (PROVED): the expected payoff is `|H| / K`; `commPayoff_eq_one_iff`
  (PROVED): it is `1` iff the vocabulary covers every meaning, i.e. it is a full signalling
  system.
* `vocab_decays_iff` (PROVED): a positive vocabulary tends to `0` iff the community has fewer
  than `n* = log λ / log (1 - ρ)` speakers per learner.
* `payoff_decays_iff` (PROVED): the expected communicative payoff `x_t / K` tends to `0` iff
  `n < n*`.
* `vocab_grows` (PROVED): if `r(n) + λ > 1`, the vocabulary grows until the cap `K` binds.
-/

namespace Anthro.Culture.Language

open Finset Filter Topology Real Anthro.Culture.Ratchet

noncomputable section

/-- DEFINITION. Expected Lewis payoff of the shared items `H` under a uniform prior. -/
def commPayoff {K : ℕ} (H : Finset (Fin K)) : ℝ := ∑ s : Fin K, if s ∈ H then 1 / (K : ℝ) else 0

/-- PROVED. The expected payoff is `|H| / K`. -/
theorem commPayoff_eq {K : ℕ} (H : Finset (Fin K)) : commPayoff H = H.card / K := by
  unfold commPayoff
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

/-- PROVED. The payoff is `1` iff the vocabulary covers every meaning (`K ≥ 1`). -/
theorem commPayoff_eq_one_iff {K : ℕ} (hK : 1 ≤ K) (H : Finset (Fin K)) :
    commPayoff H = 1 ↔ H = univ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [commPayoff_eq, div_eq_one_iff_eq hK'.ne', ← card_eq_iff_eq_univ, Fintype.card_fin]
  exact_mod_cast Iff.rfl

/-- DEFINITION. Critical number of speakers per learner, `log λ / log (1 - ρ)`. -/
def nCrit (ρ l : ℝ) : ℝ := log l / log (1 - ρ)

/-- PROVED. A positive vocabulary decays to `0` iff `n < n*` (`0 < ρ < 1`, `0 < λ`). -/
theorem vocab_decays_iff {ρ l x₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hl : 0 < l) (hx : 0 < x₀)
    (n : ℕ) :
    Tendsto (trajB (retention ρ n + l) x₀) atTop (𝓝 0) ↔ (n : ℝ) < nCrit ρ l := by
  have ha : 0 ≤ retention ρ n + l := by
    have : (1 - ρ) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold retention; linarith
  rw [cumulative_collapse_iff ha hx, threshold_iff, threshold_n_iff hρ0 hρ1 hl, nCrit]

/-- PROVED. The expected payoff `x_t / K` tends to `0` iff `n < n*` (`K > 0`). -/
theorem payoff_decays_iff {ρ l x₀ K : ℝ} (hK : 0 < K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hl : 0 < l)
    (hx : 0 < x₀) (n : ℕ) :
    Tendsto (fun t => trajB (retention ρ n + l) x₀ t / K) atTop (𝓝 0) ↔ (n : ℝ) < nCrit ρ l := by
  rw [← vocab_decays_iff hρ0 hρ1 hl hx n]
  constructor
  · intro h
    have := h.mul_const K
    simpa [div_mul_cancel₀ _ hK.ne'] using this
  · intro h
    simpa using h.div_const K

/-- PROVED. If `r(n) + λ > 1`, a positive vocabulary grows without bound (until the cap `K`,
which this linear model does not represent, binds). -/
theorem vocab_grows {ρ l x₀ : ℝ} {n : ℕ} (h : 1 < retention ρ n + l) (hx : 0 < x₀) :
    Tendsto (trajB (retention ρ n + l) x₀) atTop atTop :=
  cumulative_grows h hx

end

end Anthro.Culture.Language
