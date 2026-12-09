/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Constitution

/-!
# Corruptible enforcers: a nested principal–agent problem

After Becker and Stigler (1974), "Law Enforcement, Malfeasance, and Compensation of Enforcers",
*Journal of Legal Studies* 3 [verify], and Mookherjee and Png (1995), "Corruptible Law Enforcers:
How Should They Be Compensated?", *Economic Journal* 105 [verify]. Stylised. Every actor is a
person: an offender, an enforcer who catches them, and the enforcer's superior who pays him and
may find out.

* An offender caught by the enforcer pays the fine `F ≥ 0` if reported, or a bribe `B` if the
  enforcer takes it (DEFINITION).
* The enforcer draws wage `w` against an outside wage `u`. A bribe-taker is found out with
  probability `q` per period and dismissed (NAMED PREMISE: a bribe `B` is on offer every period).
  His problem is the captain's problem of `Constitution` with abuse gain `B`, so by
  `Constitution.captain_keeps_iff` he refuses `B` iff `(1 - δ)B ≤ δq(w - u)`; he takes it iff
  `B > k`, with `k = δq(w - u)/(1 - δ)` his *reservation bribe*.

Results:

* `takes_iff` (PROVED): the enforcer takes `B` iff `k < B`.
* `range_nonempty_iff` (PROVED): a bribe both will agree to exists iff `k < F`.
* `nash_bribe`, `nash_bribe_mem` (PROVED): splitting the surplus `F - k` equally, `B* = (k + F)/2`
  maximises the product of the gains, and lies in `(k, F) ⊆ [0, F]` when `0 ≤ k < F`.
* `deterred_corrupt_iff` (PROVED): an offender with gain `y`, caught with probability `p`, is
  deterred under corruption iff deterred without corruption at fine `B*`.
* `corruption_dilutes` (PROVED): with `p > 0` and `k < F`, some offender deterred by an honest
  fine `F` is not deterred under corruption.
* `efficiency_wage_iff` (PROVED): the enforcer refuses every bribe up to `F` iff
  `(1 - δ)F ≤ δq(w - u)`; with `δq > 0`, iff `w ≥ u + (1 - δ)F/(δq)`.

Reading (THESIS): paying enforcers a premium they stand to lose is a substitute for watching them,
and the premium needed scales with the fine they are asked to collect.
-/

namespace FortyTwo.Law.Enforcement.Corruption

open FortyTwo.Law.Enforcement.Reputation FortyTwo.Law.Enforcement.Constitution

/-- **DEFINITION. The enforcer's reservation bribe** `k = δq(w - u)/(1 - δ)`. -/
noncomputable def reservation (w u δ q : ℝ) : ℝ := δ * q * (w - u) / (1 - δ)

/-- **DEFINITION. The enforcer takes `B`** if refusing for ever is not optimal in his
keep-or-break problem. -/
def Takes (w u B δ q : ℝ) : Prop :=
  ¬ ∀ plan, (captain w u B δ q).value plan ≤ (captain w u B δ q).value Problem.keepAlways

/-- **PROVED. The enforcer takes a bribe iff it exceeds his reservation bribe.** -/
theorem takes_iff {w u B δ q : ℝ} (hw : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : Takes w u B δ q ↔ reservation w u δ q < B := by
  unfold Takes reservation
  rw [captain_keeps_iff hw hδ0 hδ1 hq0 hq1, not_le, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **DEFINITION. An agreeable bribe**: the enforcer takes it (`k < B`) and the offender prefers
it to the fine (`B ≤ F`). -/
def Agreeable (k F B : ℝ) : Prop := k < B ∧ B ≤ F

/-- **PROVED. Bribery occurs iff the bribe range is nonempty**, iff `k < F`. -/
theorem range_nonempty_iff {k F : ℝ} : (∃ B, Agreeable k F B) ↔ k < F := by
  constructor
  · rintro ⟨B, h1, h2⟩; linarith
  · intro h; exact ⟨F, h, le_rfl⟩

/-- **DEFINITION. The equal-split bribe** `B* = (k + F)/2`. -/
noncomputable def nashBribe (k F : ℝ) : ℝ := (k + F) / 2

/-- **PROVED. `B*` maximises the product of the gains** `(B - k)(F - B)`. -/
theorem nash_bribe (k F B : ℝ) :
    (B - k) * (F - B) ≤ (nashBribe k F - k) * (F - nashBribe k F) := by
  unfold nashBribe; nlinarith [sq_nonneg (B - (k + F) / 2)]

/-- **PROVED. `B*` is agreeable and lies in `[0, F]`** when `0 ≤ k < F`. -/
theorem nash_bribe_mem {k F : ℝ} (hk : 0 ≤ k) (hkF : k < F) :
    Agreeable k F (nashBribe k F) ∧ 0 ≤ nashBribe k F ∧ nashBribe k F < F := by
  unfold Agreeable nashBribe
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **DEFINITION. Deterrence.** An offender with gain `y`, caught with probability `p`, paying `x`
when caught, is deterred iff `y ≤ p·x`. -/
def Deterred (p y x : ℝ) : Prop := y ≤ p * x

open Classical in
/-- **DEFINITION. Payment when caught under corruption**: `B*` if bribery occurs, `F` if not. -/
noncomputable def payment (k F : ℝ) : ℝ := if k < F then nashBribe k F else F

/-- **PROVED. Deterrence with corruption is deterrence without it at fine `B*`.** When bribery
occurs (`k < F`), an offender is deterred under corruption iff they would be deterred by an
honest fine of `B*`. -/
theorem deterred_corrupt_iff {k F p y : ℝ} (hkF : k < F) :
    Deterred p y (payment k F) ↔ Deterred p y (nashBribe k F) := by
  unfold payment; simp [hkF]

/-- **PROVED. Corruption dilutes the fine.** With `p > 0` and `k < F`, the offender with gain
`p·(B* + F)/2` is deterred by an honest fine `F` but not under corruption. -/
theorem corruption_dilutes {k F p : ℝ} (hp : 0 < p) (hkF : k < F) :
    ∃ y, Deterred p y F ∧ ¬ Deterred p y (payment k F) := by
  refine ⟨p * ((nashBribe k F + F) / 2), ?_, ?_⟩
  · unfold Deterred nashBribe
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith
  · unfold Deterred payment
    simp only [hkF, ite_true, not_le]
    apply mul_lt_mul_of_pos_left _ hp
    unfold nashBribe; linarith

/-- **PROVED. The efficiency wage.** With `F ≥ 0`, the enforcer refuses every bribe `B ∈ [0, F]`
iff `(1 - δ)F ≤ δq(w - u)`. -/
theorem efficiency_wage_iff {w u F δ q : ℝ} (hw : 0 ≤ w) (hF : 0 ≤ F) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ B, 0 ≤ B → B ≤ F → ¬ Takes w u B δ q) ↔ (1 - δ) * F ≤ δ * q * (w - u) := by
  have h1 : 0 < 1 - δ := by linarith
  have key : ∀ B, ¬ Takes w u B δ q ↔ (1 - δ) * B ≤ δ * q * (w - u) := by
    intro B
    rw [takes_iff hw hδ0 hδ1 hq0 hq1, not_lt]
    unfold reservation
    rw [le_div_iff₀ h1]
    constructor <;> intro h <;> linarith
  constructor
  · intro h; exact (key F).mp (h F hF le_rfl)
  · intro h B _ hBF
    rw [key]
    nlinarith

/-- **PROVED. The efficiency wage in wage form.** With `δq > 0`, the condition is
`w ≥ u + (1 - δ)F/(δq)`. -/
theorem efficiency_wage_form {w u F δ q : ℝ} (hδq : 0 < δ * q) :
    (1 - δ) * F ≤ δ * q * (w - u) ↔ u + (1 - δ) * F / (δ * q) ≤ w := by
  have e : u + (1 - δ) * F / (δ * q) ≤ w ↔ (1 - δ) * F / (δ * q) ≤ w - u := by
    constructor <;> intro h <;> linarith
  rw [e, div_le_iff₀ hδq, mul_comm (w - u)]

end FortyTwo.Law.Enforcement.Corruption
