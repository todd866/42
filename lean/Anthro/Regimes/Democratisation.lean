/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Selectorate.Loyalty

/-!
# Democratisation as a credible commitment

D. Acemoglu and J. A. Robinson (2006), *Economic Origins of Dictatorship and Democracy*, Cambridge
University Press, doi 10.1017/CBO9780511510809; D. Acemoglu and J. A. Robinson (2001), "A theory
of political transitions", *American Economic Review* 91(4):938–963, doi 10.1257/aer.91.4.938;
D. Acemoglu and J. A. Robinson (2000), "Why did the West extend the franchise? Democracy,
inequality, and growth in historical perspective", *Quarterly Journal of Economics*
115(4):1167–1199, doi 10.1162/003355300555042. Stylised: no taxation costs, no repression, one
decision period.

## Setting

Two classes of persons. The elite are a share `δ` of the population and hold a share `θ` of
income, `0 < δ < θ < 1`; mean income is `1`. Citizens are the rest. The threat of revolution is
present now. All values are per person, as normalised discounted streams with discount factor
`β ∈ (0, 1)` (weight `1 - β` on now, `β` on the future).

* **Status quo**: citizens get `yP = (1 - θ)/(1 - δ)`, elite members `θ/δ`.
* **Revolution** (citizens' choice, cost share `μ ∈ [0, 1]` of income destroyed): citizens get
  `yR = (1 - μ)/(1 - δ)` for ever, elite members `0`.
* **Democracy**: full redistribution for ever: everyone gets `1`. NAMED PREMISES: the median
  person is a citizen (this needs `δ ≤ 1/2`, which `Valid` does not impose) and there is no
  deadweight cost of redistribution, so that citizen's ideal is full redistribution.
* **Concession** (a promise of redistribution without giving up power): full redistribution now;
  in each later period the threat recurs with probability `q`, and the elite redistribute only when
  it does. NAMED PREMISE (non-credibility): this is the promise's whole content. Citizens' value is
  `(1 - β) + β·(q + (1 - q)·yP)`, the elite's `(1 - β) + β·(q + (1 - q)·θ/δ)`.

Citizens revolt iff revolution is strictly better for them than what the elite offers. The elite
choose among `none`, `concede`, `democratise`; their payoff is `0` if the citizens revolt.

## Results

* `threat_iff`: a revolution threat (citizens revolt against the status quo) iff `μ < θ`.
* `noncredible_iff`: a concession fails to stop revolution iff `μ < μ*`, with
  `μ* = δ + β·(1 - q)·(θ - δ)`.
* `democracy_accepted_iff`: democracy stops revolution iff `δ ≤ μ`.
* `democratise_best_iff`: democratisation is the elite's strict best response iff the threat is
  present, promises are not credible and democracy is accepted, i.e. iff `δ ≤ μ < μ*`.
* `muStar_strictAnti_q`, `credible_no_democratisation`: the more often the threat recurs, the
  narrower the window; at `q = 1` it is empty.
* `democratisation_lowers_slack`: link to `Selectorate.Loyalty`. Moving the winning coalition from
  the elite (`δ·N`) to a majority (`N/2`) weakly lowers a leader's slack. This needs `δ ≤ 1/2`,
  which is not part of `Valid` (`Valid` allows `δ < θ < 1`).
-/

namespace Unification.Anthro.Regimes.Democratisation

noncomputable section

/-- Parameters: elite population share `δ`, elite income share `θ`, revolution cost `μ`, discount
factor `β`, recurrence probability `q`. -/
structure Params where
  δ : ℝ
  θ : ℝ
  μ : ℝ
  β : ℝ
  q : ℝ

/-- Standing assumptions. -/
structure Valid (P : Params) : Prop where
  δ_pos : 0 < P.δ
  δ_lt_θ : P.δ < P.θ
  θ_lt_one : P.θ < 1
  β_pos : 0 < P.β
  β_lt_one : P.β < 1
  q_nonneg : 0 ≤ P.q
  q_le_one : P.q ≤ 1

/-- The elite's options. -/
inductive Action
  | none
  | concede
  | democratise
  deriving DecidableEq

variable (P : Params)

/-- Citizens' status quo income. -/
def yP : ℝ := (1 - P.θ) / (1 - P.δ)

/-- Citizens' income after a revolution. -/
def yR : ℝ := (1 - P.μ) / (1 - P.δ)

/-- Citizens' value of each elite option. -/
def citizenValue : Action → ℝ
  | .none => yP P
  | .concede => (1 - P.β) + P.β * (P.q + (1 - P.q) * yP P)
  | .democratise => 1

/-- Citizens revolt iff revolution is strictly better. -/
def Revolts (a : Action) : Prop := citizenValue P a < yR P

/-- Elite value of an option if no revolution follows. -/
def eliteBase : Action → ℝ
  | .none => P.θ / P.δ
  | .concede => (1 - P.β) + P.β * (P.q + (1 - P.q) * (P.θ / P.δ))
  | .democratise => 1

open Classical in
/-- Elite payoff: `0` after a revolution. -/
def eliteValue (a : Action) : ℝ := if Revolts P a then 0 else eliteBase P a

/-- The critical revolution cost below which promises are not credible. -/
def muStar : ℝ := P.δ + P.β * (1 - P.q) * (P.θ - P.δ)

variable {P}

theorem one_sub_δ_pos (h : Valid P) : 0 < 1 - P.δ := by linarith [h.δ_lt_θ, h.θ_lt_one]

/-- **Threat.** Citizens revolt against the status quo iff `μ < θ`. -/
theorem threat_iff (h : Valid P) : Revolts P .none ↔ P.μ < P.θ := by
  unfold Revolts citizenValue yR yP
  rw [div_lt_div_iff_of_pos_right (one_sub_δ_pos h)]
  constructor <;> intro <;> linarith

/-- **Non-credibility.** A concession fails to stop revolution iff `μ < μ*`. -/
theorem noncredible_iff (h : Valid P) : Revolts P .concede ↔ P.μ < muStar P := by
  have hd := one_sub_δ_pos h
  unfold Revolts citizenValue yR yP muStar
  have e : (1 - P.β) + P.β * (P.q + (1 - P.q) * ((1 - P.θ) / (1 - P.δ))) =
      ((1 - P.δ) - P.β * (1 - P.q) * (P.θ - P.δ)) / (1 - P.δ) := by
    field_simp; ring
  rw [e, div_lt_div_iff_of_pos_right hd]
  constructor <;> intro <;> linarith

/-- **Democracy is accepted** (stops revolution) iff `δ ≤ μ`. -/
theorem democracy_accepted_iff (h : Valid P) : ¬ Revolts P .democratise ↔ P.δ ≤ P.μ := by
  have hd := one_sub_δ_pos h
  simp only [Revolts, citizenValue, yR, not_lt]
  rw [div_le_one hd]
  constructor <;> intro <;> linarith

theorem muStar_le_θ (h : Valid P) : muStar P ≤ P.θ := by
  unfold muStar
  have h1 : P.β * (1 - P.q) ≤ 1 := by
    have := h.β_lt_one; have := h.q_nonneg; have := h.β_pos
    nlinarith
  have h2 : 0 ≤ P.θ - P.δ := by linarith [h.δ_lt_θ]
  nlinarith

theorem θ_div_δ_gt_one (h : Valid P) : 1 < P.θ / P.δ := by
  rw [one_lt_div h.δ_pos]; exact h.δ_lt_θ

/-- A concession that is not met by revolution is worth at least democracy to the elite. -/
theorem concede_base_ge_one (h : Valid P) : 1 ≤ eliteBase P .concede := by
  unfold eliteBase
  have := θ_div_δ_gt_one h
  have := h.β_pos; have := h.q_le_one; have := h.q_nonneg
  nlinarith [mul_nonneg h.β_pos.le (mul_nonneg (sub_nonneg.2 h.q_le_one)
    (sub_nonneg.2 (θ_div_δ_gt_one h).le))]

theorem eliteValue_of_revolts {a : Action} (hr : Revolts P a) : eliteValue P a = 0 := by
  classical
  unfold eliteValue; exact if_pos hr

theorem eliteValue_of_not {a : Action} (hr : ¬ Revolts P a) : eliteValue P a = eliteBase P a := by
  classical
  unfold eliteValue; exact if_neg hr

theorem eliteValue_nonneg (h : Valid P) {a : Action} : 0 ≤ eliteValue P a := by
  classical
  by_cases hr : Revolts P a
  · rw [eliteValue_of_revolts hr]
  · rw [eliteValue_of_not hr]
    have := concede_base_ge_one h
    have := θ_div_δ_gt_one h
    cases a <;> simp only [eliteBase] at * <;> linarith

/-- **Democratisation is the elite's strict best response iff the threat is present, promises are
not credible and democracy is accepted**; equivalently iff `δ ≤ μ < μ*`. -/
theorem democratise_best_iff (h : Valid P) :
    ((∀ a, a ≠ Action.democratise → eliteValue P a < eliteValue P .democratise) ↔
      (Revolts P .none ∧ Revolts P .concede ∧ ¬ Revolts P .democratise)) ∧
    ((Revolts P .none ∧ Revolts P .concede ∧ ¬ Revolts P .democratise) ↔
      (P.δ ≤ P.μ ∧ P.μ < muStar P)) := by
  classical
  have hc1 := concede_base_ge_one h
  have hθ := θ_div_δ_gt_one h
  refine ⟨⟨fun hb => ?_, fun ⟨hn, hc, hd⟩ a ha => ?_⟩, ?_⟩
  · have hn := hb .none (by decide)
    have hc := hb .concede (by decide)
    -- democracy must not be revolted, else its value is 0
    have hdem : ¬ Revolts P .democratise := by
      intro hr
      rw [eliteValue_of_revolts hr] at hn
      have := eliteValue_nonneg h (a := .none)
      linarith
    rw [eliteValue_of_not hdem] at hn hc
    refine ⟨?_, ?_, hdem⟩
    · by_contra hr
      rw [eliteValue_of_not hr] at hn
      unfold eliteBase at hn; linarith
    · by_contra hr
      rw [eliteValue_of_not hr] at hc
      unfold eliteBase at hc hc1; linarith
  · rw [eliteValue_of_not hd]
    cases a with
    | none => rw [eliteValue_of_revolts hn]; exact zero_lt_one
    | concede => rw [eliteValue_of_revolts hc]; exact zero_lt_one
    | democratise => exact absurd rfl ha
  · rw [threat_iff h, noncredible_iff h, democracy_accepted_iff h]
    constructor
    · rintro ⟨-, hc, hd⟩; exact ⟨hd, hc⟩
    · rintro ⟨hd, hc⟩; exact ⟨hc.trans_le (muStar_le_θ h), hc, hd⟩

/-- **More frequent threats narrow the window.** For `q₁ < q₂`, `μ*(q₂) < μ*(q₁)`. -/
theorem muStar_strictAnti_q (h : Valid P) {q₁ q₂ : ℝ} (hq : q₁ < q₂) :
    muStar { P with q := q₂ } < muStar { P with q := q₁ } := by
  unfold muStar
  have := h.β_pos
  have : 0 < P.θ - P.δ := by linarith [h.δ_lt_θ]
  simp only
  nlinarith [mul_pos (mul_pos h.β_pos (sub_pos.2 hq)) this]

/-- **Credible promises, no democratisation.** At `q = 1` the window `δ ≤ μ < μ*` is empty. -/
theorem credible_no_democratisation (hq : P.q = 1) : ¬ (P.δ ≤ P.μ ∧ P.μ < muStar P) := by
  unfold muStar; rw [hq]; rintro ⟨h1, h2⟩; simp at h2; linarith

/-- **Link to the selectorate model.** In a selectorate of `N > 0` persons, moving the winning
coalition from the elite (`δ·N`, with `δ ≤ 1/2`; this is not implied by `Valid`) to a majority
(`N/2`) weakly lowers a leader's slack (any public-good price `p > 0`, revenue `R ≥ 0`). No
sign condition on `δ` is used by the proof; for the elite coalition to be a winning coalition in
the selectorate model one wants `0 < δ`. -/
theorem democratisation_lowers_slack {N δ p R : ℝ} (hN : 0 < N) (hδ : δ ≤ 1 / 2) (hp : 0 < p)
    (hR : 0 ≤ R) :
    Selectorate.Loyalty.slack p (N / 2) N R ≤ Selectorate.Loyalty.slack p (δ * N) N R :=
  Selectorate.Loyalty.slack_anti_W hp hN hR (by nlinarith)

end

end Unification.Anthro.Regimes.Democratisation


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
