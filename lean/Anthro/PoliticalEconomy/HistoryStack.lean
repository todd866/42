/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.DebtCodeLayer
import Unification.Engine.Performativity
import Unification.Engine.PublicPrediction

/-!
# Module 10: History as a Stack of Code Layers

Formalises the historical political economy as a **game** — who can enforce what on whom,
and at what cost — rather than fitting surface behaviour. Starting from a minimal
medieval/agrarian five-tier institutional game (`kin`, `lord`, `church`, `guild`, `crown`),
each historical era stacks an additional code layer (`coinage`, `stateCredit`,
`centralBank`, `performativePricing`) whose rule set feeds back on the underlying system.

## Main results

1. **Formalising the game & population-size invariance
   (`symmetric_tier_equilibrium_invariant_to_population`,
   `base_agrarian_game_is_nonreflexive`):**
   When individuals (`i : Fin N`) are assigned to the five institutional tiers and
   interact under the jurisdiction and enforcement-cost rules of `InstitutionalGame`,
   pure-strategy Nash equilibria of the `N`-individual `NormalGame` are characterized by
   five tier-level best-response inequalities — completely independent of population size
   `N`. At stack depth `0` (base agrarian game, camera limit), there is a unique
   non-reflexive outcome (`2^0 = 1`).
2. **Each performative layer adds reflexivity and multiplies equilibrium branches
   (`performative_layer_requires_self_inclusion`,
   `peeling_layer_reduces_reflexive_depth`,
   `performative_stack_branches_eq_two_pow`,
   `performative_stack_strictly_grows_with_depth`,
   `continuous_performative_layer_shifts_equilibrium`):**
   Directly reusing `Unification.Engine.Performativity` (`PublicationSystem`, `IsEngine`,
   `IsCamera`) and `Unification.Engine.PublicPrediction` (`ReactionModel`), any
   performative code layer (`IsEngine`) cannot be tracked by a camera-only model that
   omits the layer's own published theory. Stacking `k` performative layers with binary
   self-fulfilling theories yields exactly `2^k` self-consistent joint equilibrium
   branches, strictly doubling at every layer (`2^k < 2^(k+1)`), while peeling layers
   backward in history strictly reduces reflexive depth toward the non-reflexive base.
   Formal difficulty therefore grows with stack depth `k`, not with population size `N`.
3. **Regime conditions derived from the game: virtual credit vs bullion
   (`credit_dominates_bullion_iff`, `bullion_dominates_credit_iff`,
   `credit_advantage_strictMono_local_legitimacy`,
   `credit_advantage_strictMono_local_observability`,
   `bullion_advantage_strictMono_strangers`,
   `bullion_advantage_strictMono_mobile_violence`,
   `bullion_advantage_strictMono_army_coin`,
   `transition_cancellation_restores_credit_viability`):**
   Virtual credit beats bullion if and only if local observability, local legitimacy,
   known-party share `(1 - q)`, and low mobile violence `(1 - v)` keep credit default loss
   below net bullion cost `(cBull - armyCoin)`. Higher stranger share, mobile military
   violence, or state army coin payments shift the equilibrium strictly toward bullion.
   At crisis transitions with unpayable debt overhang, clean-slate cancellation restores
   credit viability.
4. **Empirical test against Graeber's five eras (*Debt*, chs. 8–12) — fits AND misfits
   (`graeber_base_model_fits_and_misfits`, `post1971_misfit_resolved_by_stack_layer`):**
   All historical identifications are tagged `ClaimStatus.conjecture`. Predictions are
   computed from the base game formula before comparison: the base game fits the First
   Agrarian Empires (credit), Axial Age (bullion), Middle Ages (credit), and Great
   Capitalist Empires (bullion — noting hybrid domestic credit), while explicitly
   **misfitting** the Post-1971 fiat/virtual-credit era (where high stranger share would
   predict bullion under local-only enforcement). Adding the stacked state-credit and
   central-bank settlement layer (`instCoverage`) flips Post-1971 to virtual credit,
   illustrating why higher-depth code layers alter the base regime boundary.

## Verified references and epistemic status

* D. MacKenzie (2006), *An Engine, Not a Camera: How Financial Models Shape Markets*
  (MIT Press, doi `10.7551/mitpress/9780262134606.001.0001`).
* D. Graeber (2011), *Debt: The First 5,000 Years* (Melville House, chapters 8–12:
  Axial Age, Middle Ages, Age of Great Capitalist Empires, 1971–present).
* E. Grunberg & F. Modigliani (1954), *The Predictability of Social Events*, JPE
  **62**(6), 465–478, doi `10.1086/257604`.
* H. A. Simon (1954), *Bandwagon and Underdog Effects and the Possibility of Election
  Predictions*, Public Opinion Quarterly **18**(3), 245, doi `10.1086/266513`.

**CONJECTURE (`graeberErasConjecture`, `mackenzieStackConjecture`):** Mapping historical
eras (3500 BCE–present) onto `RegimeEnv` parameter tuples and `CodeLayerKind` stacks is
explicitly labelled `ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.HistoryStack

noncomputable section

open Finset BigOperators
open Unification.Engine.Performativity
open Unification.Engine.PublicPrediction

/-! ## Institutional tiers, enforcement game, and population-size invariance -/

section InstitutionalGameDef

/-- Five historical institutional authority tiers in an agrarian/medieval polity. -/
inductive HistTier : Type
  | kin
  | lord
  | church
  | guild
  | crown
  deriving DecidableEq, Repr

instance : Fintype HistTier where
  elems := {.kin, .lord, .church, .guild, .crown}
  complete t := by cases t <;> simp

/-- Five domains of rule enforcement. -/
inductive Domain : Type
  | dispute
  | obligation
  | tax
  | trade
  | violence
  deriving DecidableEq, Repr

/-- Historical code layers stacked sequentially atop the agrarian base game. -/
inductive CodeLayerKind : Type
  | coinage
  | stateCredit
  | centralBank
  | performativePricing
  deriving DecidableEq, Repr

/-- Standard cumulative stack of `k` historical code layers (`0 ≤ k ≤ 4`):
- `0`: minimal medieval/agrarian base game (no performative code layers),
- `1`: + coinage,
- `2`: + state credit,
- `3`: + central bank,
- `4`: + performative pricing models. -/
def eraLayerStack : Fin 5 → List CodeLayerKind
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.coinage]
  | ⟨2, _⟩ => [.coinage, .stateCredit]
  | ⟨3, _⟩ => [.coinage, .stateCredit, .centralBank]
  | ⟨4, _⟩ => [.coinage, .stateCredit, .centralBank, .performativePricing]

/-- Formal specification of the institutional game: who can enforce what on whom, at what
cost, and which code layers sit atop the base rules. -/
structure InstitutionalGame where
  /-- Jurisdiction matrix: `canEnforce enforcer target domain = true` iff `enforcer`
  holds enforceable authority over `target` in `domain`. -/
  canEnforce : HistTier → HistTier → Domain → Bool
  /-- Cost borne by `enforcer` to enforce a ruling in `domain`. -/
  enforceCost : HistTier → Domain → ℝ
  /-- Active stack of historical code layers. -/
  layers : List CodeLayerKind

/-- Minimal medieval/agrarian base game (`stackDepth = 0`): local kin, lord, church,
guild, and crown jurisdictions with zero added performative financial layers. -/
def baseAgrarianGame : InstitutionalGame where
  canEnforce enforcer target dom :=
    match enforcer, target, dom with
    | .kin, .kin, .dispute => true
    | .kin, .kin, .obligation => true
    | .lord, .kin, .tax => true
    | .lord, .kin, .violence => true
    | .lord, .kin, .dispute => true
    | .church, _, .obligation => true
    | .guild, .guild, .trade => true
    | .guild, .guild, .dispute => true
    | .crown, .lord, .tax => true
    | .crown, .lord, .violence => true
    | .crown, .guild, .trade => true
    | _, _, _ => false
  enforceCost enforcer dom :=
    match enforcer, dom with
    | .kin, _ => 1
    | .guild, .trade => 2
    | .church, .obligation => 2
    | .lord, .tax => 3
    | .lord, .violence => 4
    | .crown, .violence => 6
    | _, _ => 5
  layers := []

/-- Individual compliance choice in a tier-enforced game (`comply` or `defect`). -/
inductive ComplianceAct : Type
  | comply
  | defect
  deriving DecidableEq, Repr

/-- Tier-level payoff parameters for an individual in tier `t` facing the game's
enforcement rules: compliance payoff `uComply t` vs defection payoff `uDefect t` minus
effective enforcement sanction `sanction t` (zero if no tier holds jurisdiction). -/
structure TierCompliancePayoffs where
  /-- Payoff to an individual in tier `t` who complies. -/
  uComply : HistTier → ℝ
  /-- Gross payoff to an individual in tier `t` who defects. -/
  uDefect : HistTier → ℝ
  /-- Expected enforcement penalty imposed on a defecting individual in tier `t`. -/
  sanction : HistTier → ℝ

/-- Individual-level `NormalGame` over ANY finite population `Fin N`, induced by a tier
assignment `tierOf : Fin N → HistTier` and `TierCompliancePayoffs`. Players are
individuals (`Fin N`), never unitary groups; tiers enter solely via structural payoffs. -/
def populationComplianceGame (N : ℕ) (tierOf : Fin N → HistTier)
    (pay : TierCompliancePayoffs) : NormalGame (Fin N) (fun _ => ComplianceAct) where
  payoff i s :=
    match s i with
    | .comply => pay.uComply (tierOf i)
    | .defect => pay.uDefect (tierOf i) - pay.sanction (tierOf i)

/-- Tier-level best-response rule (only 5 conditions, independent of population size `N`). -/
def tierBestResponse (pay : TierCompliancePayoffs) (t : HistTier) : ComplianceAct :=
  if pay.uDefect t - pay.sanction t < pay.uComply t then .comply else .defect

/-- **Population-size invariance of the formal game:**
For EVERY finite population size `N : ℕ` and EVERY assignment of individuals to tiers
`tierOf : Fin N → HistTier`, the individual strategy profile induced by the five
tier-level inequalities `tierBestResponse pay` is a pure-strategy Nash equilibrium of the
`N`-player `NormalGame`. Moreover, whenever the five tier inequalities are strict, it is
the **unique** strict Nash equilibrium — completely independent of `N`. -/
theorem symmetric_tier_equilibrium_invariant_to_population (N : ℕ)
    (tierOf : Fin N → HistTier) (pay : TierCompliancePayoffs) :
    (populationComplianceGame N tierOf pay).IsNashEq (fun i => tierBestResponse pay (tierOf i)) ∧
      ((∀ t : HistTier, pay.uDefect t - pay.sanction t ≠ pay.uComply t) →
        (populationComplianceGame N tierOf pay).IsStrictNashEq
            (fun i => tierBestResponse pay (tierOf i)) ∧
          ∀ s, (populationComplianceGame N tierOf pay).IsNashEq s →
            s = fun i => tierBestResponse pay (tierOf i)) := by
  have hnash : (populationComplianceGame N tierOf pay).IsNashEq
      (fun i => tierBestResponse pay (tierOf i)) := by
    intro i a'
    unfold populationComplianceGame tierBestResponse
    simp only [Function.update_self]
    by_cases hlt : pay.uDefect (tierOf i) - pay.sanction (tierOf i) < pay.uComply (tierOf i)
    · simp only [hlt, ↓reduceIte]
      cases a' <;> linarith
    · simp only [hlt, ↓reduceIte]
      cases a' <;> linarith
  refine ⟨hnash, fun hne => ?_⟩
  have hdom : ∀ i : Fin N,
      (populationComplianceGame N tierOf pay).IsStrictlyDominant i
        (tierBestResponse pay (tierOf i)) := by
    intro i s a' ha'
    unfold populationComplianceGame
    unfold tierBestResponse at ha' ⊢
    simp only [Function.update_self]
    by_cases hlt : pay.uDefect (tierOf i) - pay.sanction (tierOf i) < pay.uComply (tierOf i)
    · simp only [hlt, ↓reduceIte] at ha' ⊢
      cases a' with
      | comply => exact absurd rfl ha'
      | defect => exact hlt
    · simp only [hlt, ↓reduceIte] at ha' ⊢
      cases a' with
      | defect => exact absurd rfl ha'
      | comply =>
        have hgt : pay.uComply (tierOf i) < pay.uDefect (tierOf i) - pay.sanction (tierOf i) :=
          lt_of_le_of_ne (not_lt.mp hlt) (hne (tierOf i)).symm
        exact hgt
  exact NormalGame.strict_dominance_unique_nash hdom

end InstitutionalGameDef

/-! ## Reflexivity and formal difficulty growth with performative stack depth -/

section ReflexiveStack

/-- A performative code layer is a MacKenzie (2006) publication system (`PublicationSystem`)
that is genuinely an **engine** (`S.IsEngine`): changing the layer's published model
changes the realized system outcome. -/
structure PerformativeLayer (Theory Outcome : Type*) where
  /-- Underlying publication system mapping published model to prediction and realization. -/
  sys : PublicationSystem Theory Outcome
  /-- Proof that this code layer feeds back on the system (`IsEngine`). -/
  isEngine : sys.IsEngine

/-- **Self-inclusion theorem:**
No non-reflexive ("camera-only") predictor `c : Outcome` that omits a performative
layer's own published model `T` can accurately predict the realized outcome across all
theories: any exact model of a system containing a performative layer must include that
layer's own model as an explicit variable. -/
theorem performative_layer_requires_self_inclusion {Theory Outcome : Type*}
    (L : PerformativeLayer Theory Outcome) :
    ¬ ∃ c : Outcome, ∀ T : Theory, L.sys.realize T = c := by
  rintro ⟨c, hc⟩
  obtain ⟨T₁, T₂, hne⟩ := L.isEngine
  apply hne
  rw [hc T₁, hc T₂]

/-- Equivalence with `PublicationSystem.IsCamera`: a layer is non-reflexive (a camera) if
and only if its outcome is invariant to its published model; adding an engine breaks the
camera property (`¬ sys.IsCamera`). -/
theorem performative_layer_not_camera {Theory Outcome : Type*}
    (L : PerformativeLayer Theory Outcome) :
    ¬ L.sys.IsCamera :=
  (L.sys.isEngine_iff_not_isCamera).mp L.isEngine

/-- A stack of `k` independent binary performative code layers (`layer j` is a binary
engine where both incompatible theories `false` and `true` are self-fulfilling, as in
`Performativity.equilibriumSelectionSystem`).
- At `k = 0` (`baseAgrarianGame`), the joint theory space is `Fin 0 → Bool` (unique point).
- At depth `k`, the joint self-consistent theory-outcome tuple lies in `Fin k → Bool`. -/
def stackSystem (k : ℕ) : PublicationSystem (Fin k → Bool) (Fin k → Bool) where
  predict T := T
  realize T := T

/-- Every joint theory tuple `T : Fin k → Bool` in a `k`-layer performative stack is
self-fulfilling. -/
theorem stackSystem_all_selfFulfilling (k : ℕ) (T : Fin k → Bool) :
    (stackSystem k).IsSelfFulfilling T :=
  rfl

/-- **Base agrarian game (`k = 0`) is non-reflexive (a camera):**
With zero performative code layers, `stackSystem 0` is a camera with a unique equilibrium
branch (`Fintype.card (Fin 0 → Bool) = 1`). -/
theorem base_agrarian_game_is_nonreflexive :
    (stackSystem 0).IsCamera ∧ Fintype.card (Fin 0 → Bool) = 1 := by
  constructor
  · intro T₁ T₂
    funext i
    exact Fin.elim0 i
  · simp

/-- **Any positive stack depth `k ≥ 1` is an engine (reflexive):**
As soon as at least one performative code layer is added (`0 < k`), two incompatible
theories are both self-fulfilling and the system is an engine (`IsEngine`). -/
theorem positive_stack_is_engine {k : ℕ} (hk : 0 < k) :
    (stackSystem k).IsEngine := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  intro heq
  have h0 := congrFun heq ⟨0, hk⟩
  simp [stackSystem] at h0

/-- **Exact exponential growth of self-fulfilling equilibrium branches with stack depth:**
A stack of `k` binary performative code layers admits exactly `2 ^ k` distinct
self-consistent joint theory-outcome equilibria — completely independent of population
size `N`. -/
theorem performative_stack_branches_eq_two_pow (k : ℕ) :
    Nat.card {T : Fin k → Bool // (stackSystem k).IsSelfFulfilling T} = 2 ^ k := by
  have hequiv : {T : Fin k → Bool // (stackSystem k).IsSelfFulfilling T} ≃ (Fin k → Bool) :=
    { toFun := Subtype.val
      invFun := fun T => ⟨T, stackSystem_all_selfFulfilling k T⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card]
  simp

/-- **Adding one performative code layer strictly increases reflexive complexity:**
Every additional performative layer strictly doubles the count of self-consistent
equilibrium branches (`2^k < 2^(k+1)`), whereas peeling one layer backward in history
strictly halves it. -/
theorem performative_stack_strictly_grows_with_depth (k : ℕ) :
    Nat.card {T : Fin k → Bool // (stackSystem k).IsSelfFulfilling T} <
      Nat.card {T : Fin (k + 1) → Bool // (stackSystem (k + 1)).IsSelfFulfilling T} ∧
    Nat.card {T : Fin (k + 1) → Bool // (stackSystem (k + 1)).IsSelfFulfilling T} =
      2 * Nat.card {T : Fin k → Bool // (stackSystem k).IsSelfFulfilling T} := by
  rw [performative_stack_branches_eq_two_pow k, performative_stack_branches_eq_two_pow (k + 1)]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  exact ⟨by omega, hpow⟩

/-- **Continuous reflexive fixed-point link (`PublicPrediction`):**
For any continuous performative pricing/policy layer modelled as a `ReactionModel`
whose publication shifts the unannounced baseline (`react privateOutcome ≠ privateOutcome`),
a self-fulfilling public model exists (`exists_correct_public_prediction`), and EVERY
self-fulfilling model must differ from the unannounced baseline (`correct_public_ne_private`). -/
theorem continuous_performative_layer_shifts_equilibrium (M : ReactionModel)
    (hshift : M.react M.privateOutcome ≠ M.privateOutcome) :
    ∃ p, M.IsSelfFulfilling p ∧ p ≠ M.privateOutcome := by
  obtain ⟨p, hp⟩ := M.exists_correct_public_prediction
  exact ⟨p, hp, M.correct_public_ne_private hshift hp⟩

end ReflexiveStack

/-! ## Virtual-credit vs bullion regime conditions derived from the game -/

section GraeberRegimes

/-- Monetary settlement regime predicted by the institutional game. -/
inductive MonetaryRegime : Type
  | virtualCredit
  | bullion
  deriving DecidableEq, Repr

/-- Structural environment parameters governing the virtual-credit vs bullion game.
No group identity or era label enters the payoff formula. -/
structure RegimeEnv where
  /-- Local observability of transaction histories (`obs ∈ [0, 1]`). -/
  localObs : ℝ
  /-- Legitimacy of local enforcement tiers (`L ∈ [0, 1]`). -/
  localLeg : ℝ
  /-- Fraction of dealings among strangers (`q ∈ [0, 1]`). -/
  strangerShare : ℝ
  /-- Mobile predatory / military violence disrupting local credit ledgers (`v ∈ [0, 1]`). -/
  mobileViolence : ℝ
  /-- State demand / subsidy for paying mobile armies in standardized coin (`a ≥ 0`). -/
  armyCoinDemand : ℝ
  /-- Minting, transport, and hoarding cost of bullion settlement (`cB > 0`). -/
  bullionCost : ℝ
  /-- Transaction stake at risk of default under virtual credit (`S > 0`). -/
  stake : ℝ

/-- Effective local enforcement probability of virtual credit in the base agrarian game:
`obs * L * (1 - q) * (1 - v)`. -/
def localCreditReliability (e : RegimeEnv) : ℝ :=
  e.localObs * e.localLeg * (1 - e.strangerShare) * (1 - e.mobileViolence)

/-- Expected settlement loss of virtual credit in the base game:
`(1 - localCreditReliability e) * stake`. -/
def lossCredit (e : RegimeEnv) : ℝ :=
  (1 - localCreditReliability e) * e.stake

/-- Net settlement cost of bullion coinage: `bullionCost - armyCoinDemand`. -/
def lossBullion (e : RegimeEnv) : ℝ :=
  e.bullionCost - e.armyCoinDemand

/-- Net advantage of virtual credit over bullion (`lossBullion - lossCredit`).
Positive values mean virtual credit strictly dominates bullion. -/
def creditAdvantage (e : RegimeEnv) : ℝ :=
  lossBullion e - lossCredit e

/-- Equilibrium monetary regime predicted by the base game before comparing to history. -/
def predictedRegime (e : RegimeEnv) : MonetaryRegime :=
  if lossCredit e < lossBullion e then .virtualCredit else .bullion

/-- **Exact virtual-credit regime characterization:**
When `stake > 0`, virtual credit strictly dominates bullion if and only if local credit
reliability exceeds `1 - (bullionCost - armyCoinDemand) / stake`. -/
theorem credit_dominates_bullion_iff (e : RegimeEnv) (hS : 0 < e.stake) :
    lossCredit e < lossBullion e ↔
      1 - (e.bullionCost - e.armyCoinDemand) / e.stake < localCreditReliability e := by
  unfold lossCredit lossBullion
  have h1 : (1 - localCreditReliability e) * e.stake < e.bullionCost - e.armyCoinDemand ↔
      1 - localCreditReliability e < (e.bullionCost - e.armyCoinDemand) / e.stake :=
    (lt_div_iff₀ hS).symm
  rw [h1]
  constructor <;> intro h <;> linarith

/-- **Exact bullion regime characterization:**
When `stake > 0`, bullion strictly dominates virtual credit if and only if local credit
reliability falls strictly below `1 - (bullionCost - armyCoinDemand) / stake`. -/
theorem bullion_dominates_credit_iff (e : RegimeEnv) (hS : 0 < e.stake) :
    lossBullion e < lossCredit e ↔
      localCreditReliability e < 1 - (e.bullionCost - e.armyCoinDemand) / e.stake := by
  unfold lossCredit lossBullion
  have h1 : e.bullionCost - e.armyCoinDemand < (1 - localCreditReliability e) * e.stake ↔
      (e.bullionCost - e.armyCoinDemand) / e.stake < 1 - localCreditReliability e :=
    (div_lt_iff₀ hS).symm
  rw [h1]
  constructor <;> intro h <;> linarith

/-- **Comparative static 1:** Higher local legitimacy strictly increases virtual-credit
advantage whenever `obs > 0`, `q < 1`, `v < 1`, and `S > 0`. -/
theorem credit_advantage_strictMono_local_legitimacy {e₁ e₂ : RegimeEnv}
    (hobs : e₁.localObs = e₂.localObs) (hq : e₁.strangerShare = e₂.strangerShare)
    (hv : e₁.mobileViolence = e₂.mobileViolence) (ha : e₁.armyCoinDemand = e₂.armyCoinDemand)
    (hc : e₁.bullionCost = e₂.bullionCost) (hS : e₁.stake = e₂.stake)
    (hpos : 0 < e₁.localObs * (1 - e₁.strangerShare) * (1 - e₁.mobileViolence) * e₁.stake)
    (hL : e₁.localLeg < e₂.localLeg) :
    creditAdvantage e₁ < creditAdvantage e₂ := by
  unfold creditAdvantage lossBullion lossCredit localCreditReliability
  rw [← hobs, ← hq, ← hv, ← ha, ← hc, ← hS]
  have hdiff :
      0 < (e₁.localObs * (1 - e₁.strangerShare) * (1 - e₁.mobileViolence) * e₁.stake) *
        (e₂.localLeg - e₁.localLeg) := mul_pos hpos (sub_pos.mpr hL)
  linarith

/-- **Comparative static 2:** Higher local observability strictly increases virtual-credit
advantage whenever `L > 0`, `q < 1`, `v < 1`, and `S > 0`. -/
theorem credit_advantage_strictMono_local_observability {e₁ e₂ : RegimeEnv}
    (hL : e₁.localLeg = e₂.localLeg) (hq : e₁.strangerShare = e₂.strangerShare)
    (hv : e₁.mobileViolence = e₂.mobileViolence) (ha : e₁.armyCoinDemand = e₂.armyCoinDemand)
    (hc : e₁.bullionCost = e₂.bullionCost) (hS : e₁.stake = e₂.stake)
    (hpos : 0 < e₁.localLeg * (1 - e₁.strangerShare) * (1 - e₁.mobileViolence) * e₁.stake)
    (hobs : e₁.localObs < e₂.localObs) :
    creditAdvantage e₁ < creditAdvantage e₂ := by
  unfold creditAdvantage lossBullion lossCredit localCreditReliability
  rw [← hL, ← hq, ← hv, ← ha, ← hc, ← hS]
  have hdiff :
      0 < (e₁.localLeg * (1 - e₁.strangerShare) * (1 - e₁.mobileViolence) * e₁.stake) *
        (e₂.localObs - e₁.localObs) := mul_pos hpos (sub_pos.mpr hobs)
  linarith

/-- **Comparative static 3:** Higher stranger dominance (`q₁ < q₂`) strictly shifts the
economy toward bullion (strictly lowers `creditAdvantage`). -/
theorem bullion_advantage_strictMono_strangers {e₁ e₂ : RegimeEnv}
    (hobs : e₁.localObs = e₂.localObs) (hL : e₁.localLeg = e₂.localLeg)
    (hv : e₁.mobileViolence = e₂.mobileViolence) (ha : e₁.armyCoinDemand = e₂.armyCoinDemand)
    (hc : e₁.bullionCost = e₂.bullionCost) (hS : e₁.stake = e₂.stake)
    (hpos : 0 < e₁.localObs * e₁.localLeg * (1 - e₁.mobileViolence) * e₁.stake)
    (hq : e₁.strangerShare < e₂.strangerShare) :
    creditAdvantage e₂ < creditAdvantage e₁ := by
  unfold creditAdvantage lossBullion lossCredit localCreditReliability
  rw [← hobs, ← hL, ← hv, ← ha, ← hc, ← hS]
  have hdiff :
      0 < (e₁.localObs * e₁.localLeg * (1 - e₁.mobileViolence) * e₁.stake) *
        (e₂.strangerShare - e₁.strangerShare) := mul_pos hpos (sub_pos.mpr hq)
  linarith

/-- **Comparative static 4:** Higher mobile violence (`v₁ < v₂`) strictly shifts the
economy toward bullion (strictly lowers `creditAdvantage`). -/
theorem bullion_advantage_strictMono_mobile_violence {e₁ e₂ : RegimeEnv}
    (hobs : e₁.localObs = e₂.localObs) (hL : e₁.localLeg = e₂.localLeg)
    (hq : e₁.strangerShare = e₂.strangerShare) (ha : e₁.armyCoinDemand = e₂.armyCoinDemand)
    (hc : e₁.bullionCost = e₂.bullionCost) (hS : e₁.stake = e₂.stake)
    (hpos : 0 < e₁.localObs * e₁.localLeg * (1 - e₁.strangerShare) * e₁.stake)
    (hv : e₁.mobileViolence < e₂.mobileViolence) :
    creditAdvantage e₂ < creditAdvantage e₁ := by
  unfold creditAdvantage lossBullion lossCredit localCreditReliability
  rw [← hobs, ← hL, ← hq, ← ha, ← hc, ← hS]
  have hdiff :
      0 < (e₁.localObs * e₁.localLeg * (1 - e₁.strangerShare) * e₁.stake) *
        (e₂.mobileViolence - e₁.mobileViolence) := mul_pos hpos (sub_pos.mpr hv)
  linarith

/-- **Comparative static 5:** Higher state coin demand for paying mobile armies (`a₁ < a₂`)
strictly shifts the economy toward bullion. -/
theorem bullion_advantage_strictMono_army_coin {e₁ e₂ : RegimeEnv}
    (hobs : e₁.localObs = e₂.localObs) (hL : e₁.localLeg = e₂.localLeg)
    (hq : e₁.strangerShare = e₂.strangerShare) (hv : e₁.mobileViolence = e₂.mobileViolence)
    (hc : e₁.bullionCost = e₂.bullionCost) (hS : e₁.stake = e₂.stake)
    (ha : e₁.armyCoinDemand < e₂.armyCoinDemand) :
    creditAdvantage e₂ < creditAdvantage e₁ := by
  unfold creditAdvantage lossBullion lossCredit localCreditReliability
  rw [← hobs, ← hL, ← hq, ← hv, ← hc, ← hS]
  linarith

/-- **Transition debt cancellation restores credit viability:**
If accumulated unpayable overhang `D > 0` pushes virtual credit total loss
`lossCredit e + D` above `lossBullion e` even though clean fundamentals satisfy
`lossCredit e < lossBullion e`, a clean-slate debt cancellation (`D ↦ 0`) strictly
restores virtual-credit viability. -/
theorem transition_cancellation_restores_credit_viability (e : RegimeEnv) {D : ℝ}
    (hclean : lossCredit e < lossBullion e) (hoverhang : lossBullion e ≤ lossCredit e + D) :
    lossBullion e ≤ lossCredit e + D ∧ lossCredit e + 0 < lossBullion e := by
  exact ⟨hoverhang, by linarith⟩

/-- Extended settlement reliability when upper code layers (`stateCredit` + `centralBank`)
provide institutional stranger clearing with coverage `instCoverage ∈ [0, 1]`, replacing
missing face-to-face observability: `pLocal + instCoverage * (1 - pLocal)`. -/
def stackedCreditReliability (e : RegimeEnv) (instCoverage : ℝ) : ℝ :=
  localCreditReliability e + instCoverage * (1 - localCreditReliability e)

/-- Virtual-credit loss with institutional clearing stack layer `instCoverage`. -/
def lossCreditStacked (e : RegimeEnv) (instCoverage : ℝ) : ℝ :=
  (1 - stackedCreditReliability e instCoverage) * e.stake

/-- Adding institutional clearing (`instCoverage ∈ (0, 1]`) strictly lowers virtual-credit
settlement loss whenever `localCreditReliability e < 1` and `stake > 0`. -/
theorem stack_layer_lowers_credit_loss (e : RegimeEnv) {instCoverage : ℝ}
    (hS : 0 < e.stake) (hc : 0 < instCoverage) (hp : localCreditReliability e < 1) :
    lossCreditStacked e instCoverage < lossCredit e := by
  unfold lossCreditStacked stackedCreditReliability lossCredit
  have h1 : 0 < instCoverage * (1 - localCreditReliability e) * e.stake :=
    mul_pos (mul_pos hc (sub_pos.mpr hp)) hS
  linarith

end GraeberRegimes

/-! ## Historical test against Graeber (2011, chs. 8–12): CONJECTURE (fits and misfits) -/

section GraeberHistoricalTest

/-- Epistemic status tags for historical identifications in Module 10. -/
def graeberErasConjecture : ClaimStatus := .conjecture
def mackenzieStackConjecture : ClaimStatus := .conjecture

/-- One historical era test entry pairing structural parameters (`env`), Graeber's
historical classification (`observed`), stack depth (`depth`), and an explicit
`ClaimStatus.conjecture` tag. -/
structure HistoricalEraTest where
  /-- Era label. -/
  label : String
  /-- Epistemic status (always `.conjecture`). -/
  status : ClaimStatus
  /-- Structural regime parameters. -/
  env : RegimeEnv
  /-- Active historical code stack depth (`0..4`). -/
  stackDepth : Fin 5
  /-- Institutional clearing coverage from state-credit/central-bank layers (`0` in base). -/
  instCoverage : ℝ
  /-- Graeber (2011, chs. 8–12) historical regime classification. -/
  observed : MonetaryRegime

/-- Era 1 (CONJECTURE): First Agrarian Empires (3500–800 BCE, temple/palace virtual
credit with periodic Near Eastern clean-slate decrees). -/
def eraAgrarianEmpires : HistoricalEraTest where
  label := "First Agrarian Empires 3500-800 BCE (CONJECTURE)"
  status := .conjecture
  env := ⟨9/10, 9/10, 1/10, 1/10, 1/2, 6, 10⟩
  stackDepth := ⟨0, by decide⟩
  instCoverage := 0
  observed := .virtualCredit

/-- Era 2 (CONJECTURE): Axial Age (800 BCE–600 CE, coinage invented, mobile armies paid
in bullion coin, long-distance stranger trade). -/
def eraAxialAge : HistoricalEraTest where
  label := "Axial Age 800 BCE-600 CE (CONJECTURE)"
  status := .conjecture
  env := ⟨2/5, 1/2, 3/5, 7/10, 3, 6, 10⟩
  stackDepth := ⟨1, by decide⟩
  instCoverage := 0
  observed := .bullion

/-- Era 3 (CONJECTURE): Middle Ages (600–1450 CE, localized lord/church/guild credit,
tallies, hawala; noting partial misfit in long-distance Mediterranean/Silk Road coin). -/
def eraMiddleAges : HistoricalEraTest where
  label := "Middle Ages 600-1450 CE (CONJECTURE)"
  status := .conjecture
  env := ⟨9/10, 4/5, 1/5, 1/5, 1/2, 6, 10⟩
  stackDepth := ⟨1, by decide⟩
  instCoverage := 0
  observed := .virtualCredit

/-- Era 4 (CONJECTURE): Age of Great Capitalist Empires (1450–1971, transoceanic
stranger trade, colonial silver/gold flows, standing armies; noting partial misfit in
hybrid domestic paper credit and chartered central banks from 1694). -/
def eraCapitalistEmpires : HistoricalEraTest where
  label := "Great Capitalist Empires 1450-1971 (CONJECTURE)"
  status := .conjecture
  env := ⟨1/2, 3/5, 7/10, 3/5, 3, 6, 10⟩
  stackDepth := ⟨3, by decide⟩
  instCoverage := 0
  observed := .bullion

/-- Era 5 (CONJECTURE): Post-1971 Fiat/Virtual Credit Era (high stranger share `q = 9/10`,
yet fiat virtual credit backed by central-bank clearing & performative financial layers).
The base agrarian model EXPLICITLY MISFITS this era (predicting `.bullion`); adding the
institutional stack layer (`instCoverage = 9/10`) flips the prediction to `.virtualCredit`. -/
def eraPost1971 : HistoricalEraTest where
  label := "Post-1971 Fiat/Virtual Credit (CONJECTURE)"
  status := .conjecture
  env := ⟨3/10, 3/5, 9/10, 1/5, 1, 6, 10⟩
  stackDepth := ⟨4, by decide⟩
  instCoverage := 9/10
  observed := .virtualCredit

/-- **Pre-registered test of the base model against Graeber's 5 eras (fits AND misfit):**
Machine-checked proof that:
- Eras 1–4 match the base model's prediction (4 fits, with hybrid nuances documented),
- Era 5 (Post-1971) is an **explicit misfit** of the base local-only model
  (`predictedRegime eraPost1971.env = .bullion ≠ eraPost1971.observed`),
- Adding the stacked institutional clearing layer (`instCoverage = 9/10`) strictly flips
  Era 5 back to `.virtualCredit` (`lossCreditStacked < lossBullion`). -/
theorem graeber_base_model_fits_and_misfits :
    eraAgrarianEmpires.status = .conjecture ∧
      eraAxialAge.status = .conjecture ∧
      eraMiddleAges.status = .conjecture ∧
      eraCapitalistEmpires.status = .conjecture ∧
      eraPost1971.status = .conjecture ∧
      predictedRegime eraAgrarianEmpires.env = eraAgrarianEmpires.observed ∧
      predictedRegime eraAxialAge.env = eraAxialAge.observed ∧
      predictedRegime eraMiddleAges.env = eraMiddleAges.observed ∧
      predictedRegime eraCapitalistEmpires.env = eraCapitalistEmpires.observed ∧
      predictedRegime eraPost1971.env ≠ eraPost1971.observed ∧
      lossCreditStacked eraPost1971.env eraPost1971.instCoverage <
        lossBullion eraPost1971.env := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold predictedRegime eraAgrarianEmpires lossCredit lossBullion localCreditReliability
    split_ifs with h
    · rfl
    · exfalso; apply h; norm_num
  · unfold predictedRegime eraAxialAge lossCredit lossBullion localCreditReliability
    split_ifs with h
    · exfalso; norm_num at h
    · rfl
  · unfold predictedRegime eraMiddleAges lossCredit lossBullion localCreditReliability
    split_ifs with h
    · rfl
    · exfalso; apply h; norm_num
  · unfold predictedRegime eraCapitalistEmpires lossCredit lossBullion localCreditReliability
    split_ifs with h
    · exfalso; norm_num at h
    · rfl
  · unfold predictedRegime eraPost1971 lossCredit lossBullion localCreditReliability
    split_ifs with h
    · exfalso; norm_num at h
    · decide
  · unfold eraPost1971 lossCreditStacked stackedCreditReliability lossBullion
      localCreditReliability
    norm_num

end GraeberHistoricalTest

end

end Unification.Anthro.PoliticalEconomy.HistoryStack
