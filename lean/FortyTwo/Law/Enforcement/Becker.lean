/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Becker's maximal fine and its three classical counterpoints

G. S. Becker (1968), "Crime and Punishment: An Economic Approach", *Journal of Political Economy*
76(2), 169–217. A person weighs the gain from an offence against the expected sanction. Detection
is expensive (it needs monitors, police officers, investigators: people who must be paid), while a
fine is a transfer that costs nothing to raise up to what the offender can pay. Hence: for any
level of deterrence, set the fine at the wealth cap `W` and detect with the least probability that
still deters.

## The model

* A person with gain `g` from an offence, facing detection probability `p` and fine `f`, commits
  iff `p·f < g` (`Commits`, a DEFINITION: risk neutrality).
* A policy is *feasible* if `0 ≤ p ≤ 1` and `0 ≤ f ≤ W` (`Feasible`).
* Policing costs `c p`, strictly increasing in `p` on `[0, 1]`; fines are free.
* A policy *deters target `D`* if nobody with gain at most `D` commits (`Deters`).

## Results

* `deters_iff`: deters `D` iff `D ≤ p·f`.
* `becker_maximal_fine` (BRIDGE to Becker 1968): for `0 < D ≤ W`, the policy `(D/W, W)` is feasible
  and deters `D`; every feasible deterring policy costs at least as much, and any policy that costs
  the same has `p = D/W` and `f = W`. The cost-minimising policy is unique and uses the maximal fine.

Counterpoints (A. M. Polinsky and S. Shavell (1979), "The Optimal Tradeoff between the Probability
and Magnitude of Fines", *American Economic Review* 69(5), 880–891 [verify]; their survey
(2000), "The Economic Theory of Public Enforcement of Law", *Journal of Economic Literature* 38(1),
45–76 [verify]; G. J. Stigler (1970), "The Optimum Enforcement of Laws", *Journal of Political
Economy* 78(3), 526–536 [verify] for marginal deterrence):

* **Risk-bearing cost.** Policing cost `k·p`; people who offend anyway (mass `m`) bear a
  mean–variance risk premium `(ρ/2)·p(1-p)f²`, counted as a social cost (NAMED PREMISE). Holding
  the expected sanction `s = p·f` fixed, `maximal_fine_optimal_iff_riskAverse`: the maximal fine
  minimises social cost iff `(mρ/2)·W² ≤ k` (for `m, ρ > 0`; with `ρ = 0` the risk term vanishes
  and `becker_maximal_fine` applies). The deterrence margin is held at the expected sanction `s`
  (NAMED PREMISE: risk aversion enters the cost, not the deterrence target).
* **Wrongful conviction.** Innocent people (mass `n`) are wrongly sanctioned at rate `ε`
  *independently of the detection effort*, and each unit of sanction imposed on an innocent person
  is a social loss `κ` (NAMED PREMISE). `maximal_fine_optimal_iff_wrongful`: the maximal fine is
  optimal iff `n·ε·κ·W² ≤ k·s`: small deterrence targets favour lower fines.
  Contrast `wrongful_proportional_neutral`: if wrongful sanctions are
  proportional to the detection effort (rate `ε·p`), their cost `n·ε·κ·s` does not depend on how
  `s` is split, and the maximal fine is optimal again. The counterpoint needs error that does not
  scale with policing.
* **Marginal deterrence.** `uniform_sanction_no_marginal_deterrence`: with the same detection
  probability and the same maximal fine for a lesser and a greater offence, every person ranks the
  two offences exactly as they would with no sanctions at all. `marginal_deterrence_forces`: if
  the detection probability is common and the greater offence is to carry an extra expected
  sanction of at least `Δ > 0`, the lesser fine must sit at least `Δ/p` below `W`; and
  `marginal_deterrence_cost`: deterring the lesser offence to level `D` *and* keeping a marginal
  deterrent `Δ` needs `p ≥ (D + Δ)/W`, strictly more than the `D/W` that deterrence alone needs.

The monitored-sanction window for a commons with monitoring error (the participation side of
wrongful sanctions) is in the `Anthro.Commons.Ostrom` module (`workable_iff`); it is not repeated
here.
-/

namespace FortyTwo.Law.Enforcement.Becker

noncomputable section

/-- DEFINITION. A risk-neutral person with gain `g` commits the offence iff the expected sanction
`p·f` is below `g`. -/
def Commits (g p f : ℝ) : Prop := p * f < g

/-- DEFINITION. Detection probability in `[0, 1]`, fine in `[0, W]` (the wealth cap). -/
def Feasible (W p f : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ f ∧ f ≤ W

/-- DEFINITION. The policy deters everyone whose gain is at most `D`. -/
def Deters (D p f : ℝ) : Prop := ∀ g, g ≤ D → ¬ Commits g p f

/-- PROVED. A policy deters `D` iff the expected sanction is at least `D`. -/
theorem deters_iff {D p f : ℝ} : Deters D p f ↔ D ≤ p * f := by
  unfold Deters Commits
  constructor
  · intro h
    by_contra hlt
    exact h D le_rfl (lt_of_not_ge hlt)
  · intro h g hg
    exact not_lt.2 (le_trans hg h)

/-- **BRIDGE (Becker 1968). The maximal fine with the least deterring detection probability is the
unique cheapest way to deter.** For a strictly increasing policing cost `c` on `[0, 1]` and
`0 < D ≤ W`: `(D/W, W)` is feasible and deters `D`; every feasible deterring policy `(p, f)` costs
at least `c (D/W)`; and if it costs exactly that, then `p = D/W` and `f = W`. -/
theorem becker_maximal_fine {c : ℝ → ℝ} (hc : StrictMonoOn c (Set.Icc 0 1)) {D W : ℝ}
    (hD : 0 < D) (hDW : D ≤ W) :
    Feasible W (D / W) W ∧ Deters D (D / W) W ∧
      ∀ p f, Feasible W p f → Deters D p f →
        c (D / W) ≤ c p ∧ (c p = c (D / W) → p = D / W ∧ f = W) := by
  have hW : 0 < W := lt_of_lt_of_le hD hDW
  have hq0 : 0 ≤ D / W := div_nonneg hD.le hW.le
  have hq1 : D / W ≤ 1 := (div_le_one hW).2 hDW
  refine ⟨⟨hq0, hq1, hW.le, le_rfl⟩, deters_iff.2 (by field_simp; rfl), ?_⟩
  intro p f ⟨hp0, hp1, hf0, hfW⟩ hdet
  have hpf := deters_iff.1 hdet
  -- `D ≤ p f ≤ p W`, so `p ≥ D / W`.
  have hpW : D ≤ p * W := le_trans hpf (mul_le_mul_of_nonneg_left hfW hp0)
  have hp : D / W ≤ p := (div_le_iff₀ hW).2 hpW
  have hmono : MonotoneOn c (Set.Icc 0 1) := hc.monotoneOn
  refine ⟨hmono ⟨hq0, hq1⟩ ⟨hp0, hp1⟩ hp, fun heq => ?_⟩
  have hpeq : p = D / W := by
    by_contra hne
    have hlt : D / W < p := lt_of_le_of_ne hp (Ne.symm hne)
    have := hc ⟨hq0, hq1⟩ ⟨hp0, hp1⟩ hlt
    linarith
  refine ⟨hpeq, ?_⟩
  -- with `p = D/W`, `D ≤ (D/W) f` forces `f ≥ W`.
  rw [hpeq] at hpf
  have : D * W ≤ D * f := by
    have h' : D ≤ D * f / W := by rwa [div_mul_eq_mul_div] at hpf
    exact (le_div_iff₀ hW).1 h'
  have : W ≤ f := le_of_mul_le_mul_left this hD
  linarith

/-! ### Counterpoint 1 and 2: a cost that rises with the fine at fixed expected sanction -/

/-- **PROVED (shared algebra).** Along a fixed expected sanction, suppose social cost as a function
of the fine is `A/f + B·f` (plus a constant). With `B > 0`, `0 < s < W` and fines in `[s, W]`
(so that `p = s/f ≤ 1`), the maximal fine is cost-minimising iff `B·W² ≤ A`. -/
theorem max_minimises_iff {A B s W : ℝ} (hB : 0 < B) (hs : 0 < s) (hsW : s < W) :
    (∀ f, s ≤ f → f ≤ W → A / W + B * W ≤ A / f + B * f) ↔ B * W ^ 2 ≤ A := by
  have hW : 0 < W := hs.trans hsW
  -- key identity: (A/f + B f) - (A/W + B W) = (W - f) (A - B f W) / (f W)
  have key : ∀ f, 0 < f → A / f + B * f - (A / W + B * W) = (W - f) * (A - B * f * W) / (f * W) := by
    intro f hf
    field_simp
    ring
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    -- pick f strictly between max(s, A/(BW)) and W
    set m := max s (A / (B * W)) with hm
    have hmW : m < W := by
      refine max_lt hsW ?_
      rw [div_lt_iff₀ (mul_pos hB hW)]
      nlinarith
    set f := (m + W) / 2 with hf
    have hfm : m < f := by rw [hf]; linarith
    have hfW : f < W := by rw [hf]; linarith
    have hsf : s ≤ f := le_trans (le_max_left _ _) hfm.le
    have hfpos : 0 < f := lt_of_lt_of_le hs hsf
    have hAf : A < B * f * W := by
      have : A / (B * W) < f := lt_of_le_of_lt (le_max_right _ _) hfm
      rw [div_lt_iff₀ (mul_pos hB hW)] at this
      linarith
    have h1 := h f hsf hfW.le
    have h2 := key f hfpos
    have : (W - f) * (A - B * f * W) / (f * W) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
    linarith
  · intro hc f hsf hfW
    have hfpos : 0 < f := lt_of_lt_of_le hs hsf
    have h2 := key f hfpos
    have : 0 ≤ (W - f) * (A - B * f * W) / (f * W) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith)
      have : B * f * W ≤ B * W * W := by
        have := mul_le_mul_of_nonneg_left hfW hB.le
        nlinarith
      nlinarith
    linarith

/-- PROVED (reduction). For any cost `C p f`, comparing feasible policies with expected sanction
`s > 0` is the same as comparing fines `f ∈ [s, W]` with `p = s/f`. -/
theorem iso_sanction_reduce (C : ℝ → ℝ → ℝ) {s W : ℝ} (hs : 0 < s) :
    (∀ p f, Feasible W p f → p * f = s → C (s / W) W ≤ C p f) ↔
      (∀ f, s ≤ f → f ≤ W → C (s / W) W ≤ C (s / f) f) := by
  constructor
  · intro h f hsf hfW
    have hf : 0 < f := hs.trans_le hsf
    exact h (s / f) f ⟨div_nonneg hs.le hf.le, (div_le_one hf).2 hsf, hf.le, hfW⟩
      (by field_simp)
  · intro h p f ⟨hp0, hp1, hf0, hfW⟩ hpf
    have hf : 0 < f := by
      rcases hf0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', mul_zero] at hpf; linarith
    have hpeq : p = s / f := by field_simp; linarith
    have hsf : s ≤ f := by rw [← hpf]; nlinarith
    rw [hpeq]
    exact h f hsf hfW

/-- DEFINITION. Social cost with risk-averse offenders: policing `k·p` plus the mean–variance risk
premium `(ρ/2)·p(1-p)f²` borne by each of the `m` people who offend anyway. -/
def riskCost (k m ρ p f : ℝ) : ℝ := k * p + m * (ρ / 2 * p * (1 - p) * f ^ 2)

/-- **PROVED (model in the line of Polinsky–Shavell 1979 [verify]). With risk-bearing cost the
maximal fine is optimal only when wealth is small.** Hold the expected sanction at `s`
(`0 < s < W`), with `m, ρ > 0`. Among all feasible policies with `p·f = s`, the maximal fine
`(s/W, W)` minimises `riskCost` iff `(m·ρ/2)·W² ≤ k`. -/
theorem maximal_fine_optimal_iff_riskAverse {k m ρ s W : ℝ} (hm : 0 < m)
    (hρ : 0 < ρ) (hs : 0 < s) (hsW : s < W) :
    (∀ p f, Feasible W p f → p * f = s → riskCost k m ρ (s / W) W ≤ riskCost k m ρ p f) ↔
      m * ρ / 2 * W ^ 2 ≤ k := by
  have hW : 0 < W := hs.trans hsW
  have along : ∀ f, 0 < f → riskCost k m ρ (s / f) f =
      s * (k / f + m * ρ / 2 * f) - m * ρ / 2 * s ^ 2 := by
    intro f hf
    unfold riskCost
    field_simp
    ring
  have hB : 0 < m * ρ / 2 := by positivity
  rw [iso_sanction_reduce (riskCost k m ρ) hs, ← max_minimises_iff hB hs hsW]
  refine forall_congr' fun f => imp_congr_right fun hsf => imp_congr_right fun _ => ?_
  have hf : 0 < f := hs.trans_le hsf
  rw [along W hW, along f hf]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- DEFINITION. Social cost with wrongful sanctions independent of policing: policing `k·p` plus
`κ` per unit of sanction imposed on the `n` innocent people, each wrongly sanctioned with
probability `ε`. -/
def wrongfulCost (k n ε κ p f : ℝ) : ℝ := k * p + n * ε * κ * f

/-- **PROVED (model in the line of Polinsky–Shavell [verify]). Wrongful sanctions that do not scale
with policing make the maximal fine optimal only for large enough deterrence targets.** With
`n, ε, κ > 0` and `0 < s < W`, among feasible policies with `p·f = s` the maximal fine minimises
`wrongfulCost` iff `n·ε·κ·W² ≤ k·s`. -/
theorem maximal_fine_optimal_iff_wrongful {k n ε κ s W : ℝ} (hn : 0 < n)
    (hε : 0 < ε) (hκ : 0 < κ) (hs : 0 < s) (hsW : s < W) :
    (∀ p f, Feasible W p f → p * f = s →
        wrongfulCost k n ε κ (s / W) W ≤ wrongfulCost k n ε κ p f) ↔
      n * ε * κ * W ^ 2 ≤ k * s := by
  have hW : 0 < W := hs.trans hsW
  have along : ∀ f, 0 < f →
      wrongfulCost k n ε κ (s / f) f = s * (k / f + n * ε * κ / s * f) := by
    intro f hf
    unfold wrongfulCost
    field_simp
  have hB : 0 < n * ε * κ / s := by positivity
  have hcond : n * ε * κ / s * W ^ 2 ≤ k ↔ n * ε * κ * W ^ 2 ≤ k * s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  rw [iso_sanction_reduce (wrongfulCost k n ε κ) hs, ← hcond, ← max_minimises_iff hB hs hsW]
  refine forall_congr' fun f => imp_congr_right fun hsf => imp_congr_right fun _ => ?_
  have hf : 0 < f := hs.trans_le hsf
  rw [along W hW, along f hf]
  constructor
  · intro h; exact le_of_mul_le_mul_left h hs
  · intro h; exact mul_le_mul_of_nonneg_left h hs.le

/-- DEFINITION. Wrongful sanctions proportional to policing: each innocent person is wrongly
sanctioned with probability `ε·p`. -/
def wrongfulCostProp (k n ε κ p f : ℝ) : ℝ := k * p + n * (ε * p) * κ * f

/-- **PROVED. If wrongful sanctions scale with policing, they do not overturn Becker.** With
`k > 0` and `0 < s ≤ W`, the maximal fine `(s/W, W)` minimises `wrongfulCostProp` among all
feasible policies with `p·f = s`, whatever `n, ε, κ`. -/
theorem wrongful_proportional_neutral {k n ε κ s W : ℝ} (hk : 0 < k) (hs : 0 < s) (hsW : s ≤ W) :
    ∀ p f, Feasible W p f → p * f = s →
      wrongfulCostProp k n ε κ (s / W) W ≤ wrongfulCostProp k n ε κ p f := by
  have hW : 0 < W := hs.trans_le hsW
  intro p f hfeas hpf
  obtain ⟨hp0, -, -, hfW⟩ := hfeas
  have hpW : s / W ≤ p := by
    rw [div_le_iff₀ hW, ← hpf]
    exact mul_le_mul_of_nonneg_left hfW hp0
  have e1 : wrongfulCostProp k n ε κ (s / W) W = k * (s / W) + n * ε * κ * s := by
    unfold wrongfulCostProp; field_simp
  have e2 : wrongfulCostProp k n ε κ p f = k * p + n * ε * κ * s := by
    unfold wrongfulCostProp; rw [← hpf]; ring
  rw [e1, e2]
  nlinarith

/-! ### Counterpoint 3: marginal deterrence -/

/-- DEFINITION. A person able to commit either offence prefers the greater (gain `g₂`, sanction
`(p₂, f₂)`) to the lesser (gain `g₁`, sanction `(p₁, f₁)`). -/
def PrefersGreater (g₁ g₂ p₁ f₁ p₂ f₂ : ℝ) : Prop := g₁ - p₁ * f₁ < g₂ - p₂ * f₂

/-- **ILLUSTRATION (algebra). A single maximal sanction gives no marginal deterrence.** With a common detection
probability `p` and the maximal fine `W` on both offences, every person ranks the greater offence
against the lesser exactly as they would with no sanctions at all. -/
theorem uniform_sanction_no_marginal_deterrence (g₁ g₂ p W : ℝ) :
    PrefersGreater g₁ g₂ p W p W ↔ PrefersGreater g₁ g₂ 0 0 0 0 := by
  unfold PrefersGreater
  constructor <;> intro h <;> linarith

/-- PROVED. Under a common detection probability `p > 0`, if the greater offence is to carry at
least `Δ` more expected sanction than the lesser (`p·f₁ + Δ ≤ p·f₂`) and `f₂ ≤ W`, then the lesser
fine is at most `W - Δ/p`; for `Δ > 0` it is strictly below the maximal fine. -/
theorem marginal_deterrence_forces {p f₁ f₂ W Δ : ℝ} (hp : 0 < p) (hf₂ : f₂ ≤ W)
    (hΔ : p * f₁ + Δ ≤ p * f₂) : f₁ ≤ W - Δ / p := by
  have h1 : p * f₁ + Δ ≤ p * W := hΔ.trans (mul_le_mul_of_nonneg_left hf₂ hp.le)
  have h2 : Δ / p * p = Δ := by field_simp
  have h3 : (f₁ + Δ / p) * p ≤ W * p := by nlinarith
  have h4 := le_of_mul_le_mul_right h3 hp
  linarith

/-- **PROVED. Marginal deterrence is paid for in policing.** Under a common detection probability,
any policy with `p ≥ 0` and `f₂ ≤ W` that deters the lesser offence to level `D` (`D ≤ p·f₁`) and
keeps a marginal deterrent `Δ` (`p·f₁ + Δ ≤ p·f₂`) has `p ≥ (D + Δ)/W`; and the policy
`p = (D + Δ)/W`, `f₁ = D·W/(D + Δ)`, `f₂ = W` achieves both whenever `0 < D`, `0 ≤ Δ` and
`D + Δ ≤ W`. -/
theorem marginal_deterrence_cost {D Δ W : ℝ} (hD : 0 < D) (hΔ : 0 ≤ Δ) (hDW : D + Δ ≤ W) :
    (∀ p f₁ f₂, 0 ≤ p → f₂ ≤ W → D ≤ p * f₁ → p * f₁ + Δ ≤ p * f₂ → (D + Δ) / W ≤ p) ∧
      (D + Δ) / W ≤ 1 ∧ D ≤ (D + Δ) / W * (D * W / (D + Δ)) ∧
      (D + Δ) / W * (D * W / (D + Δ)) + Δ ≤ (D + Δ) / W * W := by
  have hW : 0 < W := by linarith
  have hDΔ : 0 < D + Δ := by linarith
  have e1 : (D + Δ) / W * (D * W / (D + Δ)) = D := by field_simp
  have e2 : (D + Δ) / W * W = D + Δ := by field_simp
  refine ⟨fun p f₁ f₂ hp hf₂ h1 h2 => ?_, (div_le_one hW).2 hDW, by rw [e1], by rw [e1, e2]⟩
  rw [div_le_iff₀ hW]
  nlinarith [mul_le_mul_of_nonneg_left hf₂ hp]

end

end FortyTwo.Law.Enforcement.Becker
