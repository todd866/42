/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Bridewealth and dowry in a stylised marriage market

Gaulin & Boster (1990, *Dowry as female competition*, American Anthropologist 92, 994–1005
[verify]); Becker (1991, *A Treatise on the Family*, enlarged ed., Harvard, ch. 3–4 [verify]);
Goody & Tambiah (1973, *Bridewealth and Dowry*, Cambridge [verify]).

## Model (DEFINITION)

Within one marriage market (a tier of a stratified society, or a whole society):

* `D` marriage positions are on offer from men's side (men times the number of wives each may
  take: `D = w N_m`), and `S` women seek marriage there.
* A marriage is worth `V_m` to the groom's side and `V_f` to the bride's side; staying
  unmarried in this market is worth `u_m` and `u_f`. Marital surpluses `S_m = V_m - u_m` and
  `S_f = V_f - u_f` are positive.
* A payment `t` passes from the groom's side to the bride's side at marriage: `t > 0` is
  bridewealth, `t < 0` is dowry.

`Stable t` (DEFINITION): both sides accept (`V_m - t ≥ u_m`, `V_f + t ≥ u_f`); if positions
go unfilled (`S < D`), no unmatched groom's side can profitably outbid (`V_m - t ≤ u_m`); if
women go unmatched (`D < S`), no unmatched bride's side can profitably underbid
(`V_f + t ≤ u_f`).

NAMED PREMISE (market premise): marriage payments are set by a stable assignment in a
market of interchangeable partners on each side, with transfers. Everything below is about
`Stable`; reading it as a claim about actual payments is CONDITIONAL on this premise.

## Main results

* `stable_of_scarce_women` (CONDITIONAL): if `S < D`, the stable payment is exactly `S_m > 0`:
  bridewealth, and the bride's side captures the whole marital surplus of the groom's side.
* `stable_of_scarce_positions` (CONDITIONAL): if `D < S`, the stable payment is exactly
  `-S_f < 0`: dowry.
* `stable_of_balanced` (CONDITIONAL): if `D = S`, every payment in `[-S_f, S_m]` is stable,
  and with both surpluses positive the market allows either sign (`balanced_sign_free`).
* `bridewealth_iff` / `dowry_iff` (CONDITIONAL): every stable payment is bridewealth (and one
  exists) iff `S < D`; every stable payment is dowry iff `D < S`. These are the exact sign
  conditions.
* `polygyny_bridewealth` (CONDITIONAL): if `D = w N_m` (each of `N_m` men may take `w` wives)
  and `S < D`, with `0 < S_m` and `0 < S_f`, every stable payment is positive (bridewealth).
-/

namespace Anthro.Demography.MarriagePayments

noncomputable section

/-- DEFINITION. Market data: positions `D`, women `S`, values and outside options. -/
structure Market where
  D : ℝ
  S : ℝ
  Vm : ℝ
  Vf : ℝ
  um : ℝ
  uf : ℝ

/-- DEFINITION. Marital surplus of the groom's side. -/
def Market.Sm (M : Market) : ℝ := M.Vm - M.um

/-- DEFINITION. Marital surplus of the bride's side. -/
def Market.Sf (M : Market) : ℝ := M.Vf - M.uf

/-- DEFINITION. Stability of payment `t` (groom's side to bride's side). -/
def Stable (M : Market) (t : ℝ) : Prop :=
  M.um ≤ M.Vm - t ∧ M.uf ≤ M.Vf + t ∧
    (M.S < M.D → M.Vm - t ≤ M.um) ∧ (M.D < M.S → M.Vf + t ≤ M.uf)

/-- CONDITIONAL (market premise). Women scarce relative to positions: the stable payment is
exactly the groom's side's surplus. -/
theorem stable_of_scarce_women (M : Market) (h : M.S < M.D) (hm : 0 < M.Sm) (hf : 0 < M.Sf)
    (t : ℝ) : Stable M t ↔ t = M.Sm := by
  unfold Stable
  unfold Market.Sf at hf
  unfold Market.Sm at hm ⊢
  constructor
  · rintro ⟨h1, -, h3, -⟩; have := h3 h; linarith
  · intro ht; subst ht
    exact ⟨by linarith, by linarith, fun _ => by linarith, fun h' => absurd h (not_lt.mpr h'.le)⟩

/-- CONDITIONAL (market premise). Positions scarce relative to women: the stable payment is
exactly minus the bride's side's surplus. -/
theorem stable_of_scarce_positions (M : Market) (h : M.D < M.S) (hm : 0 < M.Sm) (hf : 0 < M.Sf)
    (t : ℝ) : Stable M t ↔ t = -M.Sf := by
  unfold Stable
  unfold Market.Sm at hm
  unfold Market.Sf at hf ⊢
  constructor
  · rintro ⟨-, h2, -, h4⟩; have := h4 h; linarith
  · intro ht; subst ht
    exact ⟨by linarith, by linarith, fun h' => absurd h (not_lt.mpr h'.le), fun _ => by linarith⟩

/-- CONDITIONAL (market premise). Balanced market: stable payments are exactly `[-S_f, S_m]`. -/
theorem stable_of_balanced (M : Market) (h : M.D = M.S) (t : ℝ) :
    Stable M t ↔ -M.Sf ≤ t ∧ t ≤ M.Sm := by
  unfold Stable Market.Sf Market.Sm
  constructor
  · rintro ⟨h1, h2, -, -⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith, fun h' => absurd h (ne_of_gt h'), fun h' => absurd h (ne_of_lt h')⟩

/-- CONDITIONAL (market premise). Balanced market with both surpluses positive: there is a
stable bridewealth payment and a stable dowry payment, so the market does not fix the sign. -/
theorem balanced_sign_free (M : Market) (h : M.D = M.S) (hm : 0 < M.Sm) (hf : 0 < M.Sf) :
    (∃ t, Stable M t ∧ 0 < t) ∧ (∃ t, Stable M t ∧ t < 0) :=
  ⟨⟨M.Sm, (stable_of_balanced M h _).mpr ⟨by linarith, le_rfl⟩, hm⟩,
    ⟨-M.Sf, (stable_of_balanced M h _).mpr ⟨le_rfl, by linarith⟩, by linarith⟩⟩

/-- CONDITIONAL (market premise). Exact sign condition for bridewealth: with positive
surpluses, a stable payment exists and every stable payment is positive iff `S < D`. -/
theorem bridewealth_iff (M : Market) (hm : 0 < M.Sm) (hf : 0 < M.Sf) :
    ((∃ t, Stable M t) ∧ ∀ t, Stable M t → 0 < t) ↔ M.S < M.D := by
  constructor
  · rintro ⟨-, hpos⟩
    rcases lt_trichotomy M.S M.D with h | h | h
    · exact h
    · exact absurd (hpos 0 ((stable_of_balanced M h.symm 0).mpr ⟨by linarith, hm.le⟩))
        (lt_irrefl 0)
    · have := hpos _ ((stable_of_scarce_positions M h hm hf _).mpr rfl); linarith
  · intro h
    refine ⟨⟨M.Sm, (stable_of_scarce_women M h hm hf _).mpr rfl⟩, fun t ht => ?_⟩
    rw [(stable_of_scarce_women M h hm hf t).mp ht]; exact hm

/-- CONDITIONAL (market premise). Exact sign condition for dowry: with positive surpluses, a
stable payment exists and every stable payment is negative iff `D < S`. -/
theorem dowry_iff (M : Market) (hm : 0 < M.Sm) (hf : 0 < M.Sf) :
    ((∃ t, Stable M t) ∧ ∀ t, Stable M t → t < 0) ↔ M.D < M.S := by
  constructor
  · rintro ⟨-, hneg⟩
    rcases lt_trichotomy M.D M.S with h | h | h
    · exact h
    · exact absurd (hneg 0 ((stable_of_balanced M h 0).mpr ⟨by linarith, hm.le⟩))
        (lt_irrefl 0)
    · have := hneg _ ((stable_of_scarce_women M h hm hf _).mpr rfl); linarith
  · intro h
    refine ⟨⟨-M.Sf, (stable_of_scarce_positions M h hm hf _).mpr rfl⟩, fun t ht => ?_⟩
    rw [(stable_of_scarce_positions M h hm hf t).mp ht]; linarith

/-- CONDITIONAL (market premise). Polygyny: if `D = w N_m` (each of `N_m` men may take `w`
wives) and `S < D`, with both surpluses positive, every stable payment is positive. -/
theorem polygyny_bridewealth (M : Market) {w Nm : ℝ} (hD : M.D = w * Nm)
    (hfew : M.S < w * Nm) (hm : 0 < M.Sm) (hf : 0 < M.Sf) :
    ∀ t, Stable M t → 0 < t :=
  ((bridewealth_iff M hm hf).mpr (hD ▸ hfew)).2

end

end Anthro.Demography.MarriagePayments
