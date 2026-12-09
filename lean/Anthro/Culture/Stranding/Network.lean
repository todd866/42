/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Unification.Anthro.Nested
import Anthro.Culture.Ratchet

/-!
# Yield, Connectivity, and Effective Network Size

Target 1 of the coastal network contraction module (`Anthro.Culture.Stranding`).
Ecological yield and network connectivity together determine the effective connected
population `N_eff` that sustains social learning. Individuals are the sole agents;
populations and layers enter only as cardinalities and positive reals in equations.

## Model (DEFINITION)

* `NetworkLaw`: any positive map `eval : ℝ → ℝ → ℝ` from ecological yield `y > 0` and
  network connectivity `c > 0` to effective connected population `N_eff = eval y c > 0`,
  strictly increasing in yield at fixed connectivity and strictly increasing in
  connectivity at fixed yield.
* `effectivePop y c = y * c`: the canonical multiplicative law (`multiplicativeNet`),
  where local carrying capacity scales with yield `y` and connected reach scales with `c`.
* **Spine bridge to `Unification.Anthro.Nested`**: in a nested multilevel society
  `M : MultilevelSociety s k`, `|s| = meanLayerSize M m * ∏ l ∈ Finset.Ico m k, scalingRatio M l`,
  giving the exact log difference `log |s| - log (meanLayerSize M m) = ∑ l ∈ Finset.Ico m k, log (scalingRatio M l)`
  and `meanLayerSize M m < |s|` whenever some upper layer has `1 < scalingRatio M l`
  (identifying post-fragmentation `N_eff` with `meanLayerSize M m` is a modelling step,
  not an operator defined here).
* **Bridge to `Anthro.Culture.Ratchet`**: for repertoire scale `K > 0`, constant
  transmission fidelity `s ∈ (0, 1)`, and innovation rate `μ > 0`, `n₁ < n₂` implies
  `K * pstar (retention s n₁) μ < K * pstar (retention s n₂) μ`.

## Main results (PROVED unless marked)

* `effectivePop_pos`: `0 < y → 0 < c → 0 < effectivePop y c`.
* `effectivePop_strictMono_yield`, `effectivePop_strictMono_conn`: `effectivePop` is
  strictly increasing in yield and in connectivity.
* `NetworkLaw.stranding_lowers_eval`, `effectivePop_drop_lowers`: when `(y₁, c₁)` is no
  higher than `(y₂, c₂)` in either coordinate (`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly
  lower in at least one, `N_eff` is strictly lower.
* `meanLayerSize_mul_upper_prod`, `log_card_sub_log_meanLayerSize`,
  `severing_upper_layer_lowers_meanLayerSize`: in a `MultilevelSociety s k`, exact
  factorisation and log difference between `|s|` and `meanLayerSize M m`, and
  `meanLayerSize M m < |s|` whenever some upper layer `l ∈ [m, k)` has
  `1 < scalingRatio M l`.
* `ratchet_contraction_constant_fidelity`: for `K > 0`, `s ∈ (0, 1)`, `μ > 0`, and
  `n₁ < n₂`, `K * pstar (retention s n₁) μ < K * pstar (retention s n₂) μ` in
  `Anthro.Culture.Ratchet`.
-/

namespace Anthro.Culture.Stranding

open Finset BigOperators Real Unification.Anthro.Nested Anthro.Culture.Ratchet

noncomputable section

/-- DEFINITION. A general ecological-connectivity law mapping `(yield, connectivity)` on
`(0, ∞) × (0, ∞)` to an effective connected population `N_eff > 0`, strictly increasing in
both ecological yield and connectivity. -/
structure NetworkLaw where
  eval : ℝ → ℝ → ℝ
  pos : ∀ {y c : ℝ}, 0 < y → 0 < c → 0 < eval y c
  strictMono_yield : ∀ {c : ℝ}, 0 < c → ∀ {y₁ y₂ : ℝ}, 0 < y₁ → y₁ < y₂ →
    eval y₁ c < eval y₂ c
  strictMono_conn : ∀ {y : ℝ}, 0 < y → ∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ < c₂ →
    eval y c₁ < eval y c₂

/-- DEFINITION. Canonical multiplicative effective connected population `N_eff = y · c`,
where `y > 0` is ecological yield (sustainable local size) and `c > 0` is connectivity. -/
def effectivePop (y c : ℝ) : ℝ := y * c

/-- PROVED. Positive yield and positive connectivity give a positive effective population. -/
theorem effectivePop_pos {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : 0 < effectivePop y c :=
  mul_pos hy hc

/-- PROVED. At fixed positive connectivity, `effectivePop` is strictly increasing in yield. -/
theorem effectivePop_strictMono_yield {c : ℝ} (hc : 0 < c) {y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    effectivePop y₁ c < effectivePop y₂ c :=
  mul_lt_mul_of_pos_right hy hc

/-- PROVED. At fixed positive yield, `effectivePop` is strictly increasing in connectivity. -/
theorem effectivePop_strictMono_conn {y : ℝ} (hy : 0 < y) {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    effectivePop y c₁ < effectivePop y c₂ :=
  mul_lt_mul_of_pos_left hc hy

/-- DEFINITION. The canonical multiplicative law `effectivePop` packaged as a `NetworkLaw`. -/
def multiplicativeNet : NetworkLaw where
  eval := effectivePop
  pos := fun {_ _} hy hc => effectivePop_pos hy hc
  strictMono_yield := fun {_} hc {_ _} _ hy => effectivePop_strictMono_yield hc hy
  strictMono_conn := fun {_} hy {_ _} _ hc => effectivePop_strictMono_conn hy hc

/-- PROVED. Under any `NetworkLaw`, if `(y₁, c₁)` is no higher than `(y₂, c₂)` in either
coordinate (`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly lower in at least one
(`y₁ < y₂ ∨ c₁ < c₂`), then `net.eval y₁ c₁ < net.eval y₂ c₂`. -/
theorem NetworkLaw.stranding_lowers_eval (net : NetworkLaw) {y₁ y₂ c₁ c₂ : ℝ}
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hstrict : y₁ < y₂ ∨ c₁ < c₂) :
    net.eval y₁ c₁ < net.eval y₂ c₂ := by
  rcases hstrict with hylt | hclt
  · rcases eq_or_lt_of_le hc with rfl | hclt'
    · exact net.strictMono_yield hc₁ hy₁ hylt
    · exact lt_trans (net.strictMono_yield hc₁ hy₁ hylt)
        (net.strictMono_conn (lt_trans hy₁ hylt) hc₁ hclt')
  · rcases eq_or_lt_of_le hy with rfl | hylt'
    · exact net.strictMono_conn hy₁ hc₁ hclt
    · exact lt_trans (net.strictMono_yield hc₁ hy₁ hylt')
        (net.strictMono_conn (lt_trans hy₁ hylt') hc₁ hclt)

/-- PROVED. Under the multiplicative law `effectivePop y c = y * c`, if `(y₁, c₁)` is no
higher than `(y₂, c₂)` in either coordinate (`0 < y₁ ≤ y₂`, `0 < c₁ ≤ c₂`) and strictly
lower in at least one, then `effectivePop y₁ c₁ < effectivePop y₂ c₂`. -/
theorem effectivePop_drop_lowers {y₁ y₂ c₁ c₂ : ℝ}
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hstrict : y₁ < y₂ ∨ c₁ < c₂) :
    effectivePop y₁ c₁ < effectivePop y₂ c₂ :=
  multiplicativeNet.stranding_lowers_eval hy₁ hy hc₁ hc hstrict

section MultilevelSpine

variable {ι : Type*} [DecidableEq ι]

/-- PROVED (helper). Partial telescoping product of scaling ratios up to layer `m`. -/
lemma prod_scalingRatio_range {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) (m : ℕ) :
    ∏ l ∈ Finset.range m, scalingRatio M l = meanLayerSize M m := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, meanLayerSize_zero hs M]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    unfold scalingRatio
    have hm : meanLayerSize M m ≠ 0 := (meanLayerSize_pos hs M m).ne'
    field_simp [hm]

/-- PROVED. In a nested multilevel society `M : MultilevelSociety s k`, the whole network
size `|s|` factors as the mean size at layer `m ≤ k` times the product of the upper-layer
scaling ratios `∏_{l = m}^{k - 1} scalingRatio M l`. -/
theorem meanLayerSize_mul_upper_prod {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {m : ℕ} (hm : m ≤ k) :
    meanLayerSize M m * ∏ l ∈ Finset.Ico m k, scalingRatio M l = (s.card : ℝ) := by
  rw [← prod_scalingRatio_range hs M m,
    Finset.prod_range_mul_prod_Ico (fun l => scalingRatio M l) hm]
  exact prod_scalingRatio_eq_card hs M

/-- PROVED. In a `MultilevelSociety s k` with `m ≤ k`, the log difference
`Real.log |s| - Real.log (meanLayerSize M m)` equals the sum of upper-layer log scaling
ratios `∑ l ∈ Finset.Ico m k, Real.log (scalingRatio M l)`. -/
theorem log_card_sub_log_meanLayerSize {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {m : ℕ} (hm : m ≤ k) :
    Real.log (s.card : ℝ) - Real.log (meanLayerSize M m) =
      ∑ l ∈ Finset.Ico m k, Real.log (scalingRatio M l) := by
  have hprod := meanLayerSize_mul_upper_prod hs M hm
  have hmpos : 0 < meanLayerSize M m := meanLayerSize_pos hs M m
  have hsr_pos : ∀ l ∈ Finset.Ico m k, 0 < scalingRatio M l := fun l _ =>
    div_pos (meanLayerSize_pos hs M (l + 1)) (meanLayerSize_pos hs M l)
  have hup_pos : 0 < ∏ l ∈ Finset.Ico m k, scalingRatio M l :=
    Finset.prod_pos hsr_pos
  have hlog_card : Real.log (s.card : ℝ) =
      Real.log (meanLayerSize M m) +
        Real.log (∏ l ∈ Finset.Ico m k, scalingRatio M l) := by
    rw [← hprod, Real.log_mul hmpos.ne' hup_pos.ne']
  rw [hlog_card, add_sub_cancel_left, Real.log_prod]
  intro l hl
  exact (hsr_pos l hl).ne'

/-- PROVED (helper). A finite product of real numbers all `≥ 1` is `≥ 1`. -/
private lemma one_le_prod_real {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 1 ≤ f a) : 1 ≤ ∏ a ∈ S, f a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ b ∈ t, f b := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    nlinarith

/-- PROVED. If a nested multilevel society `M : MultilevelSociety s k` has at least one
upper layer `l ∈ [m, k)` with `1 < scalingRatio M l`, then the mean layer size
`meanLayerSize M m` is strictly less than the full society size `|s|`. -/
theorem severing_upper_layer_lowers_meanLayerSize {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {m : ℕ} (hm : m ≤ k)
    (hagg : ∃ l ∈ Finset.Ico m k, 1 < scalingRatio M l) :
    meanLayerSize M m < (s.card : ℝ) := by
  obtain ⟨l₀, hl₀, hlt⟩ := hagg
  have hge : ∀ l ∈ Finset.Ico m k, 1 ≤ scalingRatio M l := fun l hl =>
    scalingRatio_ge_one hs M (Finset.mem_Ico.mp hl).2
  have hprod_gt : 1 < ∏ l ∈ Finset.Ico m k, scalingRatio M l := by
    rw [← Finset.mul_prod_erase _ _ hl₀]
    have hrest : 1 ≤ ∏ l ∈ (Finset.Ico m k).erase l₀, scalingRatio M l :=
      one_le_prod_real _ _ fun l hl => hge l (Finset.mem_of_mem_erase hl)
    nlinarith
  have hmpos : 0 < meanLayerSize M m := meanLayerSize_pos hs M m
  have hfac := meanLayerSize_mul_upper_prod hs M hm
  nlinarith

end MultilevelSpine

/-- PROVED. Bridge to `Anthro.Culture.Ratchet`: for repertoire scale `K > 0`, individual
transmission fidelity `s ∈ (0, 1)`, and re-invention rate `μ > 0` held constant, `n₁ < n₂`
implies `K * pstar (retention s n₁) μ < K * pstar (retention s n₂) μ`. -/
theorem ratchet_contraction_constant_fidelity {K s μ : ℝ} (hK : 0 < K)
    (hs0 : 0 < s) (hs1 : s < 1) (hμ : 0 < μ) {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    K * pstar (retention s n₁) μ < K * pstar (retention s n₂) μ :=
  repertoire_strictMono hK hs0 hs1 hμ hn

end

end Anthro.Culture.Stranding
