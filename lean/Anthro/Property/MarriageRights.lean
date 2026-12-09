/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Bridewealth and bride service as payment for the rights a marriage transfers

See J. Goody and S. J. Tambiah (1973), *Bridewealth and Dowry*, Cambridge University Press. The
rights-transfer view used here: a marriage moves a bundle of rights from the bride's kin to the groom's
kin (her labour, her residence, the lineage membership of her children, and so on). The groom's
side pays for what it receives; the bride's kin accept only if compensated for what they lose.

Stylised model. Rights are indexed by `i`; `T` is the set of rights a given marriage transfers.
Right `i` is worth `a i` to the groom's side and its loss costs the bride's kin `c i`. Apart from
the rights, the bride's kin value the marriage itself (the alliance, a daughter settled) at `w`.
A payment `t` passes from the groom's side to the bride's kin (negative `t` would be a payment
the other way).

This complements a market model of marriage payments, in which the stable payment is set by the
scarcity of brides or of marriage positions: here the range of payments both sides accept is set
by what is transferred. The complement is prose only: this module imports no market model and
proves nothing about one.

## Results

* `acceptable_iff`: a payment is accepted by both sides iff
  `∑_{T} c - w ≤ t ≤ ∑_{T} a`; `exists_acceptable_iff`: some payment works iff the rights
  are worth more to the groom's side than their loss costs the bride's kin, net of `w`.
* `floor_insert`, `ceiling_insert`: transferring one more right `j` raises the lowest acceptable
  payment by exactly `c j` and the highest by exactly `a j`.
* `floor_mono`: more rights transferred means a higher floor (`c ≥ 0`).
* `bride_service_iff`: if payment is in labour, worth `ℓ > 0` per season to the bride's kin, the
  service is accepted by them iff it lasts at least `(∑_{T} c - w)/ℓ` seasons;
  `bride_service_mono`: transferring more rights lengthens that minimum.

Readings (that bridewealth is higher where children join the father's lineage, and that bride
service stands in for bridewealth where there is little movable wealth) are THESIS.
-/

namespace Unification.Anthro.Property.MarriageRights

open Finset

noncomputable section

variable {ι : Type*}

/-- The groom's side accepts payment `t` for rights `T`. -/
def GroomAccepts (a : ι → ℝ) (T : Finset ι) (t : ℝ) : Prop := t ≤ ∑ i ∈ T, a i

/-- The bride's kin accept payment `t` for giving up rights `T`. -/
def KinAccept (c : ι → ℝ) (w : ℝ) (T : Finset ι) (t : ℝ) : Prop := ∑ i ∈ T, c i ≤ w + t

/-- Lowest payment the bride's kin accept. -/
def floor (c : ι → ℝ) (w : ℝ) (T : Finset ι) : ℝ := ∑ i ∈ T, c i - w

/-- **The acceptable payments.** -/
theorem acceptable_iff (a c : ι → ℝ) (w : ℝ) (T : Finset ι) (t : ℝ) :
    GroomAccepts a T t ∧ KinAccept c w T t ↔ floor c w T ≤ t ∧ t ≤ ∑ i ∈ T, a i := by
  unfold GroomAccepts KinAccept floor
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Some payment works iff the transfer creates value.** -/
theorem exists_acceptable_iff (a c : ι → ℝ) (w : ℝ) (T : Finset ι) :
    (∃ t, GroomAccepts a T t ∧ KinAccept c w T t) ↔ ∑ i ∈ T, c i - w ≤ ∑ i ∈ T, a i := by
  constructor
  · rintro ⟨t, h⟩
    rw [acceptable_iff] at h
    exact h.1.trans h.2
  · intro h
    exact ⟨∑ i ∈ T, a i, (acceptable_iff a c w T _).2 ⟨h, le_rfl⟩⟩

/-- **One more right raises the floor by exactly its cost to the bride's kin.** -/
theorem floor_insert [DecidableEq ι] (c : ι → ℝ) (w : ℝ) {T : Finset ι} {j : ι} (hj : j ∉ T) :
    floor c w (insert j T) = floor c w T + c j := by
  unfold floor; rw [sum_insert hj]; ring

/-- **... and the ceiling by exactly its value to the groom's side.** -/
theorem ceiling_insert [DecidableEq ι] (a : ι → ℝ) {T : Finset ι} {j : ι} (hj : j ∉ T) :
    ∑ i ∈ insert j T, a i = ∑ i ∈ T, a i + a j := by
  rw [sum_insert hj]; ring

/-- **More rights transferred, higher floor** (`c ≥ 0`). -/
theorem floor_mono (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (w : ℝ) {T T' : Finset ι} (h : T ⊆ T') :
    floor c w T ≤ floor c w T' := by
  unfold floor
  linarith [sum_le_sum_of_subset_of_nonneg h fun i _ _ => hc i]

/-- **Bride service.** Labour worth `ℓ > 0` per season to the bride's kin, for `d` seasons: the
kin accept iff `d ≥ floor/ℓ`. -/
theorem bride_service_iff (c : ι → ℝ) (w : ℝ) (T : Finset ι) {ℓ : ℝ} (hℓ : 0 < ℓ) (d : ℝ) :
    KinAccept c w T (d * ℓ) ↔ floor c w T / ℓ ≤ d := by
  unfold KinAccept floor
  rw [div_le_iff₀ hℓ]
  constructor <;> intro h <;> linarith

/-- Transferring more rights lengthens the minimum service. -/
theorem bride_service_mono (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (w : ℝ) {T T' : Finset ι}
    (h : T ⊆ T') {ℓ : ℝ} (hℓ : 0 < ℓ) : floor c w T / ℓ ≤ floor c w T' / ℓ :=
  div_le_div_of_nonneg_right (floor_mono c hc w h) hℓ.le

/-- Witness: two rights (labour, and the children's lineage membership), each costing the
bride's kin 2 and worth 3 to the groom's side, `w = 1`: transferring only labour, the floor is 1;
transferring both, it is 3, and payments `3` and `6` are accepted by both sides while `2.9` is
refused by the bride's kin. -/
theorem witness :
    floor (fun _ : Fin 2 => (2 : ℝ)) 1 {0} = 1 ∧ floor (fun _ : Fin 2 => (2 : ℝ)) 1 univ = 3 ∧
      (GroomAccepts (fun _ : Fin 2 => (3 : ℝ)) univ 3 ∧
        KinAccept (fun _ : Fin 2 => (2 : ℝ)) 1 univ 3) ∧
      (GroomAccepts (fun _ : Fin 2 => (3 : ℝ)) univ 6 ∧
        KinAccept (fun _ : Fin 2 => (2 : ℝ)) 1 univ 6) ∧
      ¬ KinAccept (fun _ : Fin 2 => (2 : ℝ)) 1 univ (29 / 10) := by
  simp [floor, GroomAccepts, KinAccept]; norm_num

end

end Unification.Anthro.Property.MarriageRights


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
