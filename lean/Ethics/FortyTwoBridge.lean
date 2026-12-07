/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Ethics.SemanticalEmbedding
import Ethics.DyadicDeontic
import Anthro.PoliticalEconomy.RulesAndGood

/-!
# Bridge from Formal Ethics to the `42` Primitives

Connects the deontic-logic formalisations (`SemanticalEmbedding`,
`DyadicDeontic`) to `Unification.Anthro.PoliticalEconomy.RulesAndGood`:

1. **Finite deontic codes as low-dimensional rule sets (`DeonticCode`)**:
   A finite deontic code classifies each possible world `w : W` into one of `k`
   normative outcomes (`Fin k`) — for instance, tripartite status
   `{obligatory, permitted, forbidden}` (`k = 3`) or a finite tuple of `m`
   binary norms (`k = 2 ^ m`). Reusing `RulesAndGood.low_dim_rule_merges_states`
   and `RulesAndGood.low_dim_rule_cannot_determine_good`, we prove:
   * `deontic_code_merges_worlds`: Whenever `k < Fintype.card W`, distinct
     worlds receive the same deontic classification.
   * `finite_deontic_code_cannot_determine_good`: No finite deontic code with
     fewer outcomes than worlds determines an injective good `good : W → β`.
   * `boolean_norm_tuple_cannot_determine_good`: No finite list of `m` binary
     norms determines an injective good whenever `2 ^ m < Fintype.card W`.
   * `override_free_deontic_code_bounds_behaviour`: Forcing an agent's
     behaviour through a `k`-outcome `FaithfulReadout` without override bounds
     distinguishable behaviours and horizon-`n` futures by `k`.

2. **Contrary-to-duty obligations as the override structure (`CTDOverride`)**:
   A primary rule (`primary`, with compliant prescription `primaryPresc`) paired
   with a contrary-to-duty override (`ctdOverride`, governing what to do once
   `¬ primary` occurs) induces a four-tier Åqvist preference model
   (`CTDOverride.toAqvistModel`). We prove:
   * `ctd_primary_and_override_coherent`: Whenever both a fully compliant world
     and a breach-repaired world exist, unconditional primary obligation
     `O(primary | ⊤)`, compliant conditional obligation
     `O(primaryPresc | primary)`, and breach override obligation
     `O(ctdOverride | ¬primary)` hold simultaneously without contradiction
     (avoiding the flat-code SDL inconsistency `chisholm_sdl_inconsistent`).
   * `ctd_override_beats_rigid_code_welfare`: Reusing
     `RulesAndGood.total_rule_collapses_welfare` and
     `RulesAndGood.goodOptimum_positive_welfare`, moving from an override-free
     total rule (`a = 0`) to an interior override-capable balance
     (`a* = goodOptimum B k θ`) strictly improves multilevel welfare from
     non-positive to strictly positive.
-/

namespace Unification.Ethics.FortyTwoBridge

open Unification.Ethics.SemanticalEmbedding
open Unification.Ethics.DyadicDeontic
open Unification.Anthro.PoliticalEconomy.RulesAndGood
open Unification.Alignment.Readout

section FiniteDeonticCodes

/-- A finite deontic code over a world space `W` assigns each world one of `k`
discrete normative outcomes (a low-dimensional rule readout over worlds). -/
structure DeonticCode (W : Type*) (k : ℕ) where
  classify : W → Fin k

/-- Any finite deontic code with `k < |W|` outcomes merges at least two
distinct worlds into the same normative classification. -/
theorem deontic_code_merges_worlds {W : Type*} [Fintype W] {k : ℕ}
    (C : DeonticCode W k) (hdim : k < Fintype.card W) :
    ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ C.classify w₁ = C.classify w₂ :=
  low_dim_rule_merges_states C.classify hdim

/-- **Core 42 Ethics Obstruction**: No finite deontic code `C : DeonticCode W k`
with fewer outcomes than worlds (`k < |W|`) determines an injective goodness
function `good : W → β` on `W`. Directly reuses
`RulesAndGood.low_dim_rule_cannot_determine_good`. -/
theorem finite_deontic_code_cannot_determine_good {W β : Type*} [Fintype W] {k : ℕ}
    (C : DeonticCode W k) (good : W → β) (hInj : Function.Injective good)
    (hdim : k < Fintype.card W) :
    ¬ ∃ f : Fin k → β, ∀ w : W, f (C.classify w) = good w :=
  low_dim_rule_cannot_determine_good C.classify good hInj hdim

/-- Corollary for a finite tuple of `m` binary deontic norms `eval : W → Fin m → Bool`:
if `2 ^ m < |W|`, no readout `f : (Fin m → Bool) → β` through the norm profile
determines an injective good `good : W → β`. -/
theorem boolean_norm_tuple_cannot_determine_good {W β : Type*} [Fintype W] {m : ℕ}
    (eval : W → Fin m → Bool) (good : W → β) (hInj : Function.Injective good)
    (hdim : 2 ^ m < Fintype.card W) :
    ¬ ∃ f : (Fin m → Bool) → β, ∀ w : W, f (eval w) = good w := by
  let e : (Fin m → Bool) ≃ Fin (Fintype.card (Fin m → Bool)) := Fintype.equivFin (Fin m → Bool)
  have hCard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hlt : Fintype.card (Fin m → Bool) < Fintype.card W := hCard ▸ hdim
  let C : DeonticCode W (Fintype.card (Fin m → Bool)) := ⟨fun w => e (eval w)⟩
  rintro ⟨f, hf⟩
  apply finite_deontic_code_cannot_determine_good C good hInj hlt
  refine ⟨fun idx => f (e.symm idx), fun w => ?_⟩
  simp [C, hf w]

/-- Enforcing an override-free finite deontic code modeled as a `k`-state
`FaithfulReadout` bounds distinguishable one-step behaviours and horizon-`n`
futures by `k < Nat.card X`. Directly reuses
`RulesAndGood.strict_rule_without_override_collapses_complexity`. -/
theorem override_free_deontic_code_bounds_behaviour {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card X :=
  strict_rule_without_override_collapses_complexity R hdim n

end FiniteDeonticCodes

section ContraryToDutyOverride

/-- **Contrary-to-duty (CTD) obligation as an override structure** over worlds `W`:
* `primary`: the primary norm (what ought to hold ideally).
* `primaryPresc`: the prescription while complying with `primary`.
* `ctdOverride`: the fallback / override prescription once `primary` is broken. -/
structure CTDOverride (W : Type*) where
  primary : WProp W
  primaryPresc : WProp W
  ctdOverride : WProp W

namespace CTDOverride

variable {W : Type*} (S : CTDOverride W)

/-- Effective world-level compliance under the primary rule plus CTD override:
if `primary` holds, follow `primaryPresc`; if `primary` is broken, follow
`ctdOverride`. -/
def effectiveCompliant : WProp W :=
  fun w => (S.primary w → S.primaryPresc w) ∧ (¬ S.primary w → S.ctdOverride w)

/-- Four-tier deontic priority rank induced by a primary rule plus CTD override:
* `0`: primary rule kept and compliant prescription followed (`primary ∧ primaryPresc`)
* `1`: primary rule kept, compliant prescription missed (`primary ∧ ¬primaryPresc`)
* `2`: primary rule broken, CTD override followed (`¬primary ∧ ctdOverride`)
* `3`: primary rule broken, CTD override also violated (`¬primary ∧ ¬ctdOverride`) -/
noncomputable def tierRank (w : W) : ℕ :=
  open Classical in
  if S.primary w then
    if S.primaryPresc w then 0 else 1
  else
    if S.ctdOverride w then 2 else 3

/-- The Åqvist preference model induced by `S`: lower `tierRank` is strictly
better. -/
noncomputable def toAqvistModel : AqvistEModel W where
  pref u v := S.tierRank u ≤ S.tierRank v

theorem tierRank_eq_zero_iff (w : W) :
    S.tierRank w = 0 ↔ S.primary w ∧ S.primaryPresc w := by
  unfold tierRank
  open Classical in
  by_cases hp : S.primary w <;> by_cases hpp : S.primaryPresc w <;> by_cases ho : S.ctdOverride w <;>
    simp [hp, hpp, ho]

theorem tierRank_eq_two_of_breach_repaired {w : W}
    (hBreach : ¬ S.primary w) (hOv : S.ctdOverride w) :
    S.tierRank w = 2 := by
  unfold tierRank
  open Classical in
  simp [hBreach, hOv]

theorem tierRank_eq_three_of_breach_unrepaired {w : W}
    (hBreach : ¬ S.primary w) (hNotOv : ¬ S.ctdOverride w) :
    S.tierRank w = 3 := by
  unfold tierRank
  open Classical in
  simp [hBreach, hNotOv]

/-- **Coherence of the CTD override structure**:
Whenever a fully compliant world `wIdeal` (`primary ∧ primaryPresc`) and a
breach-repaired world `wRepair` (`¬primary ∧ ctdOverride`) exist, the induced
Åqvist model simultaneously validates at every world `w`:
1. Unconditional primary obligation `O(primary | ⊤)`;
2. Compliant conditional obligation `O(primaryPresc | primary)`;
3. Contrary-to-duty override obligation `O(ctdOverride | ¬primary)`;
4. Non-triviality on breach: `¬ O(¬ctdOverride | ¬primary)`.

Unlike flat SDL (`SemanticalEmbedding.SDLFrame.chisholm_sdl_inconsistent`),
violating `primary` activates the override layer cleanly without contradiction. -/
theorem ctd_primary_and_override_coherent
    (hIdeal : ∃ w, S.primary w ∧ S.primaryPresc w)
    (hRepair : ∃ w, ¬ S.primary w ∧ S.ctdOverride w) (w : W) :
    S.toAqvistModel.Ouncond S.primary w ∧
    S.toAqvistModel.O S.primaryPresc S.primary w ∧
    S.toAqvistModel.O S.ctdOverride (wNot S.primary) w ∧
    ¬ S.toAqvistModel.O (wNot S.ctdOverride) (wNot S.primary) w := by
  obtain ⟨w₀, hP₀, hPP₀⟩ := hIdeal
  obtain ⟨w₂, hNotP₂, hOv₂⟩ := hRepair
  have hRank0 : S.tierRank w₀ = 0 := (S.tierRank_eq_zero_iff w₀).mpr ⟨hP₀, hPP₀⟩
  have hRank2 : S.tierRank w₂ = 2 := S.tierRank_eq_two_of_breach_repaired hNotP₂ hOv₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) O(primary | ⊤)
    intro v ⟨_, hBest⟩
    have hle : S.tierRank v ≤ 0 := hRank0 ▸ hBest w₀ trivial
    exact ((S.tierRank_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hle)).1
  · -- (2) O(primaryPresc | primary)
    intro v ⟨_, hBest⟩
    have hle : S.tierRank v ≤ 0 := hRank0 ▸ hBest w₀ hP₀
    exact ((S.tierRank_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hle)).2
  · -- (3) O(ctdOverride | ¬primary)
    intro v ⟨hNotPv, hBest⟩
    have hle : S.tierRank v ≤ 2 := hRank2 ▸ hBest w₂ hNotP₂
    exact Classical.byContradiction fun hNotOv => by
      have h3 : S.tierRank v = 3 := S.tierRank_eq_three_of_breach_unrepaired hNotPv hNotOv
      omega
  · -- (4) ¬ O(¬ctdOverride | ¬primary): w₂ is an optimal ¬primary-world satisfying ctdOverride.
    intro hO
    have hOpt2 : S.toAqvistModel.opt (wNot S.primary) w₂ := by
      refine ⟨hNotP₂, fun v hNotPv => ?_⟩
      show S.tierRank w₂ ≤ S.tierRank v
      rw [hRank2]
      by_cases hOvV : S.ctdOverride v
      · rw [S.tierRank_eq_two_of_breach_repaired hNotPv hOvV]
      · rw [S.tierRank_eq_three_of_breach_unrepaired hNotPv hOvV]
        omega
    exact hO w₂ hOpt2 hOv₂

/-- At any breach-repaired world (`¬primary ∧ ctdOverride`), effective
compliance holds even though the primary rule has been broken. -/
theorem breach_repaired_is_effectively_compliant {w : W}
    (hBreach : ¬ S.primary w) (hOv : S.ctdOverride w) :
    S.effectiveCompliant w :=
  ⟨fun hP => absurd hP hBreach, fun _ => hOv⟩

end CTDOverride

/-- **Welfare comparison (override-free total code vs override-capable balance)**:
Reusing `RulesAndGood.total_rule_collapses_welfare` and
`RulesAndGood.goodOptimum_positive_welfare`, a rigid override-free code (`a = 0`)
yields non-positive multilevel welfare, whereas an interior override-capable
operating point `a* = goodOptimum B k θ` lies strictly in `(0, B)` and achieves
strictly positive multilevel welfare strictly above the rigid code. -/
theorem ctd_override_beats_rigid_code_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 ≤ k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    multilevelWelfare B k θ 0 ≤ 0 ∧
      0 < goodOptimum B k θ ∧
      goodOptimum B k θ < B ∧
      multilevelWelfare B k θ 0 < multilevelWelfare B k θ (goodOptimum B k θ) := by
  have hZero : multilevelWelfare B k θ 0 ≤ 0 := by
    rw [total_rule_collapses_welfare]
    have hNonneg : 0 ≤ k * (θ * B) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  have hInt := goodOptimum_interior hB hk hθ0 hθ1
  have hPos := goodOptimum_positive_welfare hB hk hθ0 hθ1
  exact ⟨hZero, hInt.1, hInt.2, lt_of_le_of_lt hZero hPos⟩

end ContraryToDutyOverride

end Unification.Ethics.FortyTwoBridge
