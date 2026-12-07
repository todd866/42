import Lean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Unification.Landauer
import Unification.Signalling.Classical
import Unification.Signalling.Record

/-!
# Reversible talk and an irreversible badge

Landauer (1961, *IBM J. Res. Dev.* 5, 183–191, doi 10.1147/rd.53.0183) bounds
the heat of erasing one bit by `k_B T ln 2`. Bérut, Arakelyan, Petrosyan,
Ciliberto, Dillenschneider and Lutz (2012, *Nature* 483, 187–189,
doi 10.1038/nature10872) measured that bound. The bound itself is already
`Unification.Landauer.landauer_bit_erasure`, proved from the Clausius field.
This file does not derive it again.

A registration that returns the memory to its initial distribution can
deliver zero heat to the bath (`retractable_zero_heat`). A signal both types
can send at that zero net cost is an equal-cost signal. Equal cost admits no
strict separating equilibrium (`SpenceGrafen.equalCost_no_strict_separating`)
and leaves the pooling equilibrium (`SpenceGrafen.equalCost_pooling_equilibrium`).
That is cheap talk. Aligned cheap talk can still be fully revealing when the
sender is handed its type (`aligned_cheap_talk_fully_informative`); the
revealing there is not a separation by cost.

A signal whose registration erases one uniform bit carries the Landauer floor.
Under `SpenceGrafen.DifferentialCost`, `separating_of_differential` places the
wage gap strictly below the low type's ornate cost, and that cost is at least
`k_B T ln 2`. The same floor is the heat of the one-bit commitment record
(`Record.commitment_write_heat` at `n = 2`, `m = 1`).

Players are individuals.
-/

namespace Unification.Signalling.PhysicsLinks.Honesty

open Unification.Landauer
open Unification.Signalling.Classical

/-- A retractable registration ends where it began. Zero heat delivered to the
bath meets the Clausius field, so the signal can be cheap. -/
theorem retractable_zero_heat {Ω : Type*} [Fintype Ω] (bath : ThermalBath) (p : ProbDist Ω) :
    ∃ proc : ThermodynamicProcess (Ω := Ω) bath,
      proc.initial = p ∧ proc.final = p ∧ proc.heat = 0 := by
  refine ⟨{
    initial := p
    final := p
    heat := 0
    second_law := ?_ }, rfl, rfl, rfl⟩
  exact second_law_of_heat_ge_entropy_drop p p (by simp [sub_self, mul_zero])

/-- Both types pay nothing for either message. Quiet is already free in
`SpenceGrafen`; the ornate message is free too when the registration is
retracted. -/
def cheapCost : SenderType → Msg → ℚ
  | _, _ => 0

def cheapGame : SpenceGrafen where
  wageLow := 0
  wageHigh := 1
  wage_lt := zero_lt_one
  cost := cheapCost
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg := fun _ _ => le_rfl

theorem cheapGame_equalCost : cheapGame.EqualCost := by
  intro s
  cases s <;> rfl

/-- A retractable signal, priced at zero for both types, cannot strictly
separate them. This is `SpenceGrafen.equalCost_no_strict_separating`. -/
theorem retractable_no_strict_separating (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : cheapGame.StrictIC send belief) : False :=
  SpenceGrafen.equalCost_no_strict_separating cheapGame cheapGame_equalCost send belief hSep hOn
    hIC

/-- What remains is pooling: both send the quiet message and the receiver
ignores it (`SpenceGrafen.equalCost_pooling_equilibrium`). -/
theorem retractable_pools :
    SpenceGrafen.Pooling SpenceGrafen.poolingSend ∧
      cheapGame.WeakIC SpenceGrafen.poolingSend SpenceGrafen.poolingBelief :=
  SpenceGrafen.equalCost_pooling_equilibrium cheapGame cheapGame_equalCost

/-- Aligned cheap talk, by name. Honest free speech is fully revealing when
the sender is handed its type (`aligned_cheap_talk_fully_informative`). That
revelation is not a cost separation. -/
theorem aligned_cheap_talk_named :
    fullyRevealing honest ∧ senderIC 0 honest ∧ receiverIC honest :=
  aligned_cheap_talk_fully_informative

/-- Misaligned cheap talk, by name. No fully revealing protocol is
incentive-compatible (`misaligned_no_fully_revealing`), and the messages are
still free. -/
theorem misaligned_cheap_talk_named :
    ∀ p : CheapTalk, fullyRevealing p → ¬ senderIC 1 p :=
  misaligned_no_fully_revealing

/-- An ornate message registered by erasing one uniform bit. The low type's
cost, read in energy units, is at least the heat of that erasure. -/
structure IrreversibleBadge (bath : ThermalBath) where
  game : SpenceGrafen
  erasure : ThermodynamicProcess (Ω := Bool) bath
  erasure_init : erasure.initial = ProbDist.uniformBit
  erasure_final : erasure.final = ProbDist.pointMass false
  low_cost_ge_heat : erasure.heat ≤ (game.cost .low .ornate : ℝ)

/-- Landauer's floor on the irreversible badge, imported from
`landauer_bit_erasure`. -/
theorem irreversible_cost_floor {bath : ThermalBath} (B : IrreversibleBadge bath) :
    bath.kT * Real.log 2 ≤ (B.game.cost .low .ornate : ℝ) :=
  le_trans (landauer_bit_erasure B.erasure false B.erasure_init B.erasure_final)
    B.low_cost_ge_heat

/-- The separating window of `separating_of_differential` sits strictly below
the low type's ornate cost, and that cost is at least `k_B T ln 2`. -/
theorem separating_window_above_floor {bath : ThermalBath} (B : IrreversibleBadge bath)
    (hdiff : B.game.DifferentialCost) :
    B.game.StrictIC SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ∧
      SpenceGrafen.Separating SpenceGrafen.separatingSend ∧
        (∀ t, SpenceGrafen.separatingBelief (SpenceGrafen.separatingSend t) = t) ∧
          bath.kT * Real.log 2 ≤ (B.game.cost .low .ornate : ℝ) ∧
            (B.game.wageGap : ℝ) < (B.game.cost .low .ornate : ℝ) := by
  obtain ⟨hIC, hSep, hRev⟩ := SpenceGrafen.separating_of_differential B.game hdiff
  refine ⟨hIC, hSep, hRev, irreversible_cost_floor B, ?_⟩
  exact Rat.cast_lt.mpr hdiff.2

/-- The same floor paid by both types is an equal cost. It does not strictly
separate (`equalCost_no_strict_separating`). The differential has to sit
above the shared floor. -/
theorem shared_floor_no_strict_separating {bath : ThermalBath} (B : IrreversibleBadge bath)
    (hEq : B.game.EqualCost) (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : B.game.StrictIC send belief) : False :=
  SpenceGrafen.equalCost_no_strict_separating B.game hEq send belief hSep hOn hIC

/-- One bit ruled out of two actions. `Record.commitment_write_heat` prices
that record at `k_B T log 2`, the same floor as `landauer_bit_erasure`.
`Record.binary_record_matches_commitment` is the matching entropy drop. -/
theorem binary_commitment_matches_bit {bath : ThermalBath}
    (R : Unification.Signalling.Record.CommitmentRecord bath) (hn : R.n = 2) (hm : R.m = 1) :
    bath.kT * Real.log 2 ≤ R.proc.heat := by
  have h := Unification.Signalling.Record.commitment_write_heat R
  have hsub : R.n - R.m = 1 := by
    rw [hn, hm]
  have hden : ((R.n - R.m : ℕ) : ℝ) = 1 := by
    rw [hsub]
    exact Nat.cast_one
  have hlog :
      Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) = Real.log 2 := by
    rw [hden, hn, div_one]
    exact congrArg Real.log (by norm_num : ((2 : ℕ) : ℝ) = 2)
  rw [hlog] at h
  exact h

open Lean Elab Command in
elab "audit_axioms " id:ident : command => do
  let n ← liftCoreM <| Lean.resolveGlobalConstNoOverload id
  let ax ← collectAxioms n
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let bad := ax.filter fun a => !allowed.contains a
  if bad.isEmpty then
    logInfo m!"collectAxioms {n}: {ax.toList}"
  else
    throwError m!"collectAxioms {n} uses {bad.toList}; allowed {allowed.toList}"

audit_axioms retractable_zero_heat
audit_axioms cheapGame_equalCost
audit_axioms retractable_no_strict_separating
audit_axioms retractable_pools
audit_axioms aligned_cheap_talk_named
audit_axioms misaligned_cheap_talk_named
audit_axioms irreversible_cost_floor
audit_axioms separating_window_above_floor
audit_axioms shared_floor_no_strict_separating
audit_axioms binary_commitment_matches_bit

#print axioms Unification.Signalling.PhysicsLinks.Honesty.retractable_zero_heat
#print axioms Unification.Signalling.PhysicsLinks.Honesty.cheapGame_equalCost
#print axioms Unification.Signalling.PhysicsLinks.Honesty.retractable_no_strict_separating
#print axioms Unification.Signalling.PhysicsLinks.Honesty.retractable_pools
#print axioms Unification.Signalling.PhysicsLinks.Honesty.aligned_cheap_talk_named
#print axioms Unification.Signalling.PhysicsLinks.Honesty.misaligned_cheap_talk_named
#print axioms Unification.Signalling.PhysicsLinks.Honesty.irreversible_cost_floor
#print axioms Unification.Signalling.PhysicsLinks.Honesty.separating_window_above_floor
#print axioms Unification.Signalling.PhysicsLinks.Honesty.shared_floor_no_strict_separating
#print axioms Unification.Signalling.PhysicsLinks.Honesty.binary_commitment_matches_bit

end Unification.Signalling.PhysicsLinks.Honesty
