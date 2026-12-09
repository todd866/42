/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Moral hazard with linear contracts (Holmström and Milgrom 1987, linear case)

An owner (the principal, a person) hires a manager or worker (the agent, a person) whose effort
`e` she cannot observe. Output is `x = e + ε` with `ε` normal, mean `0`, variance `σ² = v`: so
`x ∼ N(e, v)`. The contract is linear: the agent is paid `α + β x`. Effort costs the agent
`k e²/2`. The agent has constant absolute risk aversion `r > 0` (utility `-exp(-r w)`); the
owner is risk neutral. The agent's reservation certainty equivalent is `ū`.

## Main results

* `cara_certainty_equivalent` (BRIDGE): with normal output, the agent's certainty equivalent is
  `α + β e - k e²/2 - r v β²/2`. Computed from the Gaussian moment generating function, not
  assumed.
* `agent_effort`: the agent's unique best effort is `β / k`.
* `expected_profit`: the owner's expected profit is `e - α - β e`.
* `optimal_contract` (BRIDGE, Holmström and Milgrom 1987): among all linear contracts accepted by
  the agent (at her best effort), the owner's expected profit is maximised exactly at the piece
  rate `β* = 1/(1 + r k v)`, with `α` making the agent indifferent.
* `betaStar_strictAnti_r`, `betaStar_strictAnti_v`: `β*` falls strictly with risk aversion and
  with output variance.
* `betaStar_pos`, `betaStar_tendsto_r`, `betaStar_tendsto_v`, `betaStar_ge`: full insurance
  (`β = 0`) is never optimal at finite parameters; `β*` tends to `0` as `r → ∞` or `v → ∞`, and
  stays at least `1/(1 + M)` while `r k v ≤ M`.
* `betaStar_eq_one_iff`: the agent bears all risk (`β* = 1`) iff `r v = 0`.

## References

* B. Holmström and P. Milgrom (1987), "Aggregation and linearity in the provision of
  intertemporal incentives", *Econometrica* 55(2), 303–328.
-/

namespace FortyTwo.Economics.PrincipalAgent

open MeasureTheory ProbabilityTheory Real Filter Topology

/-- DEFINITION. The agent's expected utility `E[-exp(-r(α + β x - k e²/2))]` with
`x ∼ N(e, v)`. -/
noncomputable def expUtil (r α β k e : ℝ) (v : NNReal) : ℝ :=
  ∫ x, -exp (-r * (α + β * x - k * e ^ 2 / 2)) ∂(gaussianReal e v)

/-- DEFINITION. The certainty equivalent `c` with `-exp(-r c)` equal to expected utility. -/
noncomputable def certEquiv (r α β k e : ℝ) (v : NNReal) : ℝ :=
  -log (-expUtil r α β k e v) / r

/-- DEFINITION. The closed form `α + β e - k e²/2 - r v β²/2`. -/
noncomputable def ce (r α β k e : ℝ) (v : NNReal) : ℝ :=
  α + β * e - k * e ^ 2 / 2 - r * v * β ^ 2 / 2

/-- PROVED (helper). Expected utility is `-exp(-r ce)`. -/
lemma expUtil_eq (r α β k e : ℝ) (v : NNReal) :
    expUtil r α β k e v = -exp (-r * ce r α β k e v) := by
  unfold expUtil
  have h : ∀ x : ℝ, -exp (-r * (α + β * x - k * e ^ 2 / 2)) =
      -exp (-r * (α - k * e ^ 2 / 2)) * exp ((-r * β) * id x) := by
    intro x
    rw [neg_mul (rexp _) (rexp _), ← exp_add]; congr 2; simp only [id]; ring
  simp_rw [h]
  rw [integral_const_mul]
  have hm : ∫ x, exp ((-r * β) * id x) ∂(gaussianReal e v) = mgf id (gaussianReal e v) (-r * β) :=
    rfl
  rw [hm, mgf_id_gaussianReal, neg_mul, ← exp_add]
  unfold ce; congr 2; ring

/-- BRIDGE (CARA utility with normal outcomes). The certainty equivalent is
`α + β e - k e²/2 - r v β²/2`. -/
theorem cara_certainty_equivalent {r : ℝ} (hr : r ≠ 0) (α β k e : ℝ) (v : NNReal) :
    certEquiv r α β k e v = ce r α β k e v := by
  unfold certEquiv
  rw [expUtil_eq, neg_neg, log_exp]
  field_simp

/-- PROVED. The agent's best effort under piece rate `β` is `β / k`, uniquely: any other effort
gives a strictly lower certainty equivalent. -/
theorem agent_effort {r α β k : ℝ} (hk : 0 < k) (v : NNReal) (e : ℝ) (he : e ≠ β / k) :
    ce r α β k e v < ce r α β k (β / k) v := by
  unfold ce
  have : 0 < k / 2 * (e - β / k) ^ 2 := by
    have : e - β / k ≠ 0 := sub_ne_zero.2 he
    positivity
  have e2 : ce r α β k (β / k) v - ce r α β k e v = k / 2 * (e - β / k) ^ 2 := by
    unfold ce; field_simp; ring
  unfold ce at e2
  linarith

/-- PROVED. The owner's expected profit `E[x - (α + β x)]` is `e - α - β e`. -/
theorem expected_profit (α β e : ℝ) (v : NNReal) :
    ∫ x, (x - (α + β * x)) ∂(gaussianReal e v) = e - α - β * e := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal e v) :=
    (memLp_id_gaussianReal (μ := e) (v := v) 1).integrable le_rfl
  have : ∀ x : ℝ, x - (α + β * x) = (1 - β) * x - α := fun x => by ring
  simp_rw [this]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp; ring

/-- DEFINITION. The optimal piece rate `1/(1 + r k v)`. -/
noncomputable def betaStar (r k v : ℝ) : ℝ := 1 / (1 + r * k * v)

/-- DEFINITION. The owner's expected profit when the agent takes her best effort `β / k`. -/
noncomputable def profit (α β k : ℝ) : ℝ := β / k - α - β * (β / k)

/-- DEFINITION. The agent accepts the contract: her certainty equivalent at best effort is at
least `ū`. -/
def Accepts (r α β k ū : ℝ) (v : NNReal) : Prop := ū ≤ ce r α β k (β / k) v

/-- DEFINITION. The fixed payment making the agent indifferent at piece rate `β`. -/
noncomputable def alphaBind (r β k ū : ℝ) (v : NNReal) : ℝ :=
  ū - β * (β / k) + k * (β / k) ^ 2 / 2 + r * v * β ^ 2 / 2

/-- BRIDGE (Holmström and Milgrom 1987, linear case). With `k > 0`, `r ≥ 0`: the contract
`(alphaBind β*, β*)` with `β* = 1/(1 + r k v)` is accepted, and every accepted linear contract
gives the owner at most its expected profit, with equality only at `β = β*`. -/
theorem optimal_contract {r k ū : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (v : NNReal) :
    Accepts r (alphaBind r (betaStar r k v) k ū v) (betaStar r k v) k ū v ∧
      ∀ α β, Accepts r α β k ū v →
        profit α β k ≤ profit (alphaBind r (betaStar r k v) k ū v) (betaStar r k v) k ∧
          (profit α β k = profit (alphaBind r (betaStar r k v) k ū v) (betaStar r k v) k →
            β = betaStar r k v) := by
  have hv : (0 : ℝ) ≤ v := v.2
  have hD : 0 < 1 + r * k * v := by positivity
  set b := betaStar r k v with hb
  have hbD : b * (1 + r * k * v) = 1 := by rw [hb, betaStar]; field_simp
  -- profit with binding participation, as a function of `β`
  have hS : ∀ β, profit (alphaBind r β k ū v) β k =
      β / k - β ^ 2 * (1 + r * k * v) / (2 * k) - ū := by
    intro β; unfold profit alphaBind; field_simp; ring
  have hgap : ∀ β, profit (alphaBind r b k ū v) b k - profit (alphaBind r β k ū v) β k =
      (1 + r * k * v) / (2 * k) * (β - b) ^ 2 := by
    intro β
    rw [hS, hS]
    have : b = 1 / (1 + r * k * v) := rfl
    rw [this]; field_simp; ring
  have hle : ∀ α β, Accepts r α β k ū v → profit α β k ≤ profit (alphaBind r β k ū v) β k := by
    intro α β h
    unfold Accepts ce at h
    unfold profit alphaBind
    linarith
  refine ⟨?_, fun α β h => ⟨?_, fun heq => ?_⟩⟩
  · unfold Accepts alphaBind ce; linarith
  · have := hgap β
    have : 0 ≤ (1 + r * k * v) / (2 * k) * (β - b) ^ 2 := by positivity
    linarith [hle α β h]
  · have h1 := hle α β h
    have h2 := hgap β
    have h3 : (1 + r * k * v) / (2 * k) * (β - b) ^ 2 ≤ 0 := by linarith
    have hc : 0 < (1 + r * k * v) / (2 * k) := by positivity
    have : (β - b) ^ 2 ≤ 0 := by
      by_contra hne; push Not at hne; nlinarith
    have : β - b = 0 := by nlinarith [sq_nonneg (β - b)]
    linarith

/-- PROVED. `β*` falls strictly with risk aversion (for `k v > 0`, `r ≥ 0`). -/
theorem betaStar_strictAnti_r {k v : ℝ} (hkv : 0 < k * v) :
    StrictAntiOn (fun r => betaStar r k v) (Set.Ici 0) := by
  intro r₁ h₁ r₂ h₂ h
  simp only [Set.mem_Ici] at h₁ h₂
  unfold betaStar
  have hp1 : 0 < 1 + r₁ * k * v := by nlinarith
  apply one_div_lt_one_div_of_lt hp1
  nlinarith

/-- PROVED. `β*` falls strictly with output variance (for `r k > 0`, `v ≥ 0`). -/
theorem betaStar_strictAnti_v {r k : ℝ} (hrk : 0 < r * k) :
    StrictAntiOn (fun v => betaStar r k v) (Set.Ici 0) := by
  intro v₁ h₁ v₂ h₂ h
  simp only [Set.mem_Ici] at h₁ h₂
  unfold betaStar
  have hp1 : 0 < 1 + r * k * v₁ := by nlinarith
  apply one_div_lt_one_div_of_lt hp1
  nlinarith

/-- PROVED. Full insurance is never optimal at finite parameters: `β* > 0`. -/
theorem betaStar_pos {r k v : ℝ} (h : 0 ≤ r * k * v) : 0 < betaStar r k v := by
  unfold betaStar; positivity

/-- PROVED. `β*` stays at least `1/(1 + M)` while `r k v ≤ M`: incentives vanish only if
`r k v` grows without bound. -/
theorem betaStar_ge {r k v M : ℝ} (h0 : 0 ≤ r * k * v) (hM : r * k * v ≤ M) :
    1 / (1 + M) ≤ betaStar r k v := by
  unfold betaStar
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- PROVED. As risk aversion grows without bound (`k v > 0`), `β* → 0`: full insurance in the
limit. -/
theorem betaStar_tendsto_r {k v : ℝ} (hkv : 0 < k * v) :
    Tendsto (fun r => betaStar r k v) atTop (𝓝 0) := by
  unfold betaStar
  have : Tendsto (fun r : ℝ => 1 + r * k * v) atTop atTop := by
    have : (fun r : ℝ => 1 + r * k * v) = fun r => 1 + r * (k * v) := by funext r; ring
    rw [this]
    exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hkv)
  exact this.inv_tendsto_atTop.congr fun x => by simp

/-- PROVED. As output variance grows without bound (`r k > 0`), `β* → 0`. -/
theorem betaStar_tendsto_v {r k : ℝ} (hrk : 0 < r * k) :
    Tendsto (fun v => betaStar r k v) atTop (𝓝 0) := by
  unfold betaStar
  have : Tendsto (fun v : ℝ => 1 + r * k * v) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hrk)
  exact this.inv_tendsto_atTop.congr fun x => by simp

/-- PROVED. The agent bears all the risk (`β* = 1`) iff `r v = 0` (with `k > 0`): a risk-neutral
agent, or no uncertainty. -/
theorem betaStar_eq_one_iff {r k v : ℝ} (hk : 0 < k) (h0 : 0 ≤ r * k * v) :
    betaStar r k v = 1 ↔ r * v = 0 := by
  unfold betaStar
  rw [div_eq_one_iff_eq (by linarith)]
  constructor
  · intro h
    have : r * k * v = 0 := by linarith
    have : k * (r * v) = 0 := by linarith [this]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  · intro h
    have : r * k * v = k * (r * v) := by ring
    rw [this, h]; ring

/-! ### The optimal contract in primitives -/

/-- PROVED (helper). With `r ≠ 0` and `k > 0`, an effort maximising the agent's certainty
equivalent is `β / k`. -/
lemma best_effort_eq {r α β k e : ℝ} (hr : r ≠ 0) (hk : 0 < k) (v : NNReal)
    (hbest : ∀ e', certEquiv r α β k e' v ≤ certEquiv r α β k e v) : e = β / k := by
  by_contra hne
  have h1 := hbest (β / k)
  rw [cara_certainty_equivalent hr, cara_certainty_equivalent hr] at h1
  have h2 := agent_effort (r := r) (α := α) hk v e hne
  linarith

/-- BRIDGE (Holmström and Milgrom 1987, linear case), stated in primitives. Let `r > 0`,
`k > 0`. Call `(α, β, e)` feasible if `e` maximises the agent's certainty equivalent (defined
from expected CARA utility under `x ∼ N(e, v)`) and that certainty equivalent is at least `ū`.
Then the contract `β* = 1/(1 + r k v)` with fixed pay `alphaBind` and effort `β*/k` is
feasible, and every feasible `(α, β, e)` gives the owner an expected profit (a Gaussian
integral) no larger, with equality only at `β = β*`. -/
theorem optimal_contract_primitive {r k ū : ℝ} (hr : 0 < r) (hk : 0 < k) (v : NNReal) :
    let b := betaStar r k v
    let a := alphaBind r b k ū v
    ((∀ e', certEquiv r a b k e' v ≤ certEquiv r a b k (b / k) v) ∧
        ū ≤ certEquiv r a b k (b / k) v) ∧
      ∀ α β e, (∀ e', certEquiv r α β k e' v ≤ certEquiv r α β k e v) →
        ū ≤ certEquiv r α β k e v →
        (∫ x, (x - (α + β * x)) ∂(gaussianReal e v) ≤
            ∫ x, (x - (a + b * x)) ∂(gaussianReal (b / k) v)) ∧
          (∫ x, (x - (α + β * x)) ∂(gaussianReal e v) =
              ∫ x, (x - (a + b * x)) ∂(gaussianReal (b / k) v) → β = b) := by
  intro b a
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨hacc, hopt⟩ := optimal_contract (ū := ū) hk hr.le v
  have hprof : ∀ α β, ∫ x, (x - (α + β * x)) ∂(gaussianReal (β / k) v) = profit α β k := by
    intro α β; rw [expected_profit]; unfold profit; ring
  refine ⟨⟨fun e' => ?_, ?_⟩, fun α β e hbest hacc' => ?_⟩
  · rw [cara_certainty_equivalent hr0, cara_certainty_equivalent hr0]
    rcases eq_or_ne e' (b / k) with h | h
    · rw [h]
    · exact (agent_effort hk v e' h).le
  · rw [cara_certainty_equivalent hr0]; exact hacc
  · have he := best_effort_eq hr0 hk v hbest
    subst he
    rw [cara_certainty_equivalent hr0] at hacc'
    rw [hprof, hprof]
    exact hopt α β hacc'

end FortyTwo.Economics.PrincipalAgent
