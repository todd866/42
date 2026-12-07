/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.AuthorityGradient
import Anthro.Religion.UndefinedGood
import Anthro.Religion.RulingsAndDrift

/-!
# Religion Module 3: Uncontested Classical Pilots and Cross-Tradition Compressions

Formalizes each tradition's own classical reasoning structure — **never issuing rulings on
contested questions** — and labels every identification of a scriptural or juristic text
with a formal projection or parameter as `ClaimStatus.conjecture`, citing the tradition's
own primary sources.

## Contents

1. **Pilot 1 — Classical Islamic *Maqāṣid* & *Rukhṣah* (uncontested classical rulings):**
   * The five *ḍarūriyyāt* (*dīn* religion, *nafs* life, *ʿaql* intellect, *nasl* lineage,
     *māl* property) as articulated by Abū Ḥāmid al-Ghazālī (*al-Mustaṣfā min ʿilm
     al-uṣūl*) and systematized into *ḍarūriyyāt* / *ḥājiyyāt* / *taḥsīniyyāt* by Abū Isḥāq
     al-Shāṭibī (*al-Muwāfaqāt fī uṣūl al-sharīʿa*). Consistent with Module 1
     (`UndefinedGood`), these five ends enter as **pedagogical projections** toward an
     undefined good, not as an ontological definition of it.
   * **Ramadan fasting exemption (`ramadan_fasting_exemption_iff`,
     `ramadan_classical_pilot_general`, `ramadan_classical_pilot_witness`):**
     Reproduces the uncontested classical rulings (Qur'an 2:184–185; classical legal maxim
     *al-mashaqqah tajlibu al-taysīr*, "hardship begets ease"): healthy residents fast; the
     sick and travellers receive the *rukhṣah* to defer and make up days (*qaḍāʾ*), derived
     from fixed weights on *dīn* and *nafs*.
   * **Shortened prayer on journeys (`prayer_shortening_iff`,
     `prayer_classical_pilot_general`, `prayer_classical_pilot_witness`):**
     Reproduces classical *qaṣr al-ṣalāh* (Qur'an 4:101): four-rakʿah obligatory prayers
     remain four when resident and shorten to two on travel under the same fixed weights.

2. **Parallel Compression 1 — Christian Compression (Matthew 22:37–40 & Augustine):**
   * **Two great commandments (`two_commandments_compress_monotone_code`,
     `two_commandments_do_not_exhaust_good`):** Matthew 22:37–40 (echoing Deuteronomy 6:5
     and Leviticus 19:18; "On these two commandments hang all the Law and the Prophets")
     compresses any `N`-rule code whose precepts are monotone in the two-commandment score
     without loss of optimal action ordering, while by Module 1 still never exhausting an
     undefined higher-dimensional good.
   * **Augustine's *Dilige, et quod vis fac* (`augustine_dilige_reversal`,
     `augustine_dilige_witness`):** Verified source: Augustine, *In epistulam Ioannis ad
     Parthos tractatus* 7.8 (*"Semel ergo breve praeceptum tibi praecipitur: Dilige, et quod
     vis fac: sive taceas, dilectione taceas; sive clames, dilectione clames; sive emendes,
     dilectione emendes; sive parcas, dilectione parcas: radix sit intus dilectionis, non
     potest de ista radice nisi bonum existere"*). Proves how a single fixed root (`dilectio`)
     strictly derives opposite surface acts (silence vs. outcry; sparing vs. correction)
     across different circumstances.

3. **Parallel Compression 2 — Talmudic Minority Preservation & *Taʿamei ha-Mitzvot*:**
   * **Preservation of minority opinions (`eduyot_minority_preservation_strictly_improves_adaptation`,
     `eduyot_pluralism_prevents_authority_trap`):** *Mishnah Eduyot* 1:5 (recording minority
     opinions so a later court may rely on them) and *Bavli Eruvin* 13b (*elu va-elu divrei
     Elohim ḥayyim*). Preserving minority rulings strictly improves adaptation under
     circumstance drift and keeps the authority gradient shallow (reusing
     `AuthorityGradient`).
   * ***Taʿamei ha-mitzvot* as exposed definitions (`solomon_exposed_definition_gap`,
     `exposed_rationale_override_incurs_hidden_risk`,
     `pedagogical_taam_preserves_safety`):** *Bavli Sanhedrin* 21b (King Solomon overriding
     Deuteronomy 17:16–17 because its rationale *taʿam* was stated) and Maimonides, *Guide of
     the Perplexed* III.26. When a commandment guards against `exposedRisk + unexposedRisk`,
     an agent treating the exposed projection as the whole definition ("finger for the moon")
     perceives a strictly positive override gain while incurring a strictly negative true
     outcome whenever `exposedRisk < complianceCost < exposedRisk + unexposedRisk`.
-/

namespace Unification.Anthro.Religion.ClassicalPilots

noncomputable section

open Finset BigOperators
open Unification.Anthro.PoliticalEconomy
open Unification.Anthro.PoliticalEconomy.AuthorityGradient
open Unification.Anthro.Religion.UndefinedGood
open Unification.Anthro.Religion.RulingsAndDrift

/-! ## Epistemic Status Tags (All Text-to-Formal Identifications Are Conjectures) -/

/-- CONJECTURE: Mapping al-Ghazālī's five *ḍarūriyyāt* (*al-Mustaṣfā min ʿilm al-uṣūl*)
and al-Shāṭibī's *maqāṣid* framework (*al-Muwāfaqāt fī uṣūl al-sharīʿa*) onto the five-axis
pedagogical projection family `Maqsid`. -/
def maqasidGhazaliShatibiConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping the classical Ramadan fasting exemption for the sick and travellers
(Qur'an 2:184–185; maxim *al-mashaqqah tajlibu al-taysīr*) onto `fastingSystem`. -/
def ramadanRukhsaConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping classical shortened travel prayer (*qaṣr al-ṣalāh*, Qur'an 4:101)
onto `prayerSystem`. -/
def travelQasrConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping the two great commandments (Matthew 22:37–40; Deut 6:5; Lev 19:18)
onto two-projection monotone rule compression. -/
def twoCommandmentsMatthewConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping Augustine's *In epistulam Ioannis ad Parthos tractatus* 7.8
(*"Dilige, et quod vis fac"*) onto circumstance-dependent single-root action derivation. -/
def augustineDiligeConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping *Mishnah Eduyot* 1:5 and *Bavli Eruvin* 13b (preservation of
minority legal opinions) onto adaptive archive choice and shallow authority gradients. -/
def talmudEduyotMinorityConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Mapping *Bavli Sanhedrin* 21b (King Solomon and revealed rationales) and
Maimonides (*Guide of the Perplexed* III.26) onto exposed-projection override risk. -/
def taameiHaMitzvotSanhedrinConjecture : ClaimStatus := .conjecture

/-! ## Section 1: Classical *Maqāṣid* Projections and Uncontested *Rukhṣah* Pilots -/

section MaqasidPilots

/-- The five classical *ḍarūriyyāt* (essential pedagogical projections of *maqāṣid
al-sharīʿa*, al-Ghazālī *al-Mustaṣfā*, al-Shāṭibī *al-Muwāfaqāt*). Treated strictly as
projections toward an undefined good (Module 1), never as an ontological definition. -/
inductive Maqsid : Type
  | din   -- Preservation of religion (*ḥifẓ al-dīn*)
  | nafs  -- Preservation of life / protection from severe hardship (*ḥifẓ al-nafs*)
  | aql   -- Preservation of intellect (*ḥifẓ al-ʿaql*)
  | nasl  -- Preservation of lineage / offspring (*ḥifẓ al-nasl*)
  | mal   -- Preservation of property (*ḥifẓ al-māl*)
  deriving DecidableEq, Repr

namespace Maqsid

/-- Canonical index in `Fin 5`. -/
def toFin : Maqsid → Fin 5
  | .din  => ⟨0, by decide⟩
  | .nafs => ⟨1, by decide⟩
  | .aql  => ⟨2, by decide⟩
  | .nasl => ⟨3, by decide⟩
  | .mal  => ⟨4, by decide⟩

instance : Fintype Maqsid where
  elems := {.din, .nafs, .aql, .nasl, .mal}
  complete m := by cases m <;> simp

theorem card_maqsid : Fintype.card Maqsid = 5 := rfl

end Maqsid

/-! ### Pilot 1A: Ramadan Fasting Exemption (*Rukhṣah*, Qur'an 2:184–185) -/

/-- Circumstances in the uncontested classical Ramadan fasting pilot. -/
inductive FastingCircumstance : Type
  | healthyResident
  | sick
  | traveller
  deriving DecidableEq, Repr

/-- Candidate rulings in the uncontested classical Ramadan fasting pilot. -/
inductive FastingRuling : Type
  | fastNow
  | deferMakeUp
  deriving DecidableEq, Repr

/-- Parameters for the Ramadan fasting *rukhṣah* projection system.
`wDin` and `wNafs` are fixed across all three circumstances. -/
structure FastingParams where
  wDin : ℝ
  wNafs : ℝ
  timelyBonus : ℝ
  harmHealthy : ℝ
  harmSick : ℝ
  harmTravel : ℝ
  harmDefer : ℝ

/-- Physiological / hardship burden on *nafs* when fasting in circumstance `c`. -/
def fastingBurden (p : FastingParams) : FastingCircumstance → ℝ
  | .healthyResident => p.harmHealthy
  | .sick => p.harmSick
  | .traveller => p.harmTravel

/-- Five-*maqāṣid* `ProjectionSystem` for the Ramadan fasting pilot.
Projection 0 (`din`) records timely Ramadan observance (`timelyBonus` for `.fastNow`, `0`
for `.deferMakeUp`, which preserves the underlying duty via later *qaḍāʾ*).
Projection 1 (`nafs`) records `-burden` (harm avoided).
Projections 2–4 (`aql`, `nasl`, `mal`) carry zero differential weight in this pilot. -/
def fastingSystem (p : FastingParams) :
    ProjectionSystem FastingCircumstance FastingRuling 5 where
  w j :=
    if j = Maqsid.din.toFin then p.wDin
    else if j = Maqsid.nafs.toFin then p.wNafs
    else 0
  eval j c r :=
    if j = Maqsid.din.toFin then
      match r with
      | .fastNow => p.timelyBonus
      | .deferMakeUp => 0
    else if j = Maqsid.nafs.toFin then
      match r with
      | .fastNow => -(fastingBurden p c)
      | .deferMakeUp => -p.harmDefer
    else 0

/-- Exact closed form for `rulingScore (fastingSystem p) c .fastNow`. -/
theorem fastingScore_fastNow (p : FastingParams) (c : FastingCircumstance) :
    rulingScore (fastingSystem p) c .fastNow =
      p.wDin * p.timelyBonus - p.wNafs * fastingBurden p c := by
  unfold rulingScore fastingSystem
  rw [Fin.sum_univ_five]
  simp [Maqsid.toFin]
  ring

/-- Exact closed form for `rulingScore (fastingSystem p) c .deferMakeUp`. -/
theorem fastingScore_deferMakeUp (p : FastingParams) (c : FastingCircumstance) :
    rulingScore (fastingSystem p) c .deferMakeUp = -(p.wNafs * p.harmDefer) := by
  unfold rulingScore fastingSystem
  rw [Fin.sum_univ_five]
  simp [Maqsid.toFin]

/-- Exact score advantage of deferring (`.deferMakeUp`) over fasting now (`.fastNow`):
`wNafs * (fastingBurden p c - harmDefer) - wDin * timelyBonus`. -/
def fastingDeferAdvantage (p : FastingParams) (c : FastingCircumstance) : ℝ :=
  p.wNafs * (fastingBurden p c - p.harmDefer) - p.wDin * p.timelyBonus

theorem fastingDeferAdvantage_eq (p : FastingParams) (c : FastingCircumstance) :
    rulingScore (fastingSystem p) c .deferMakeUp -
        rulingScore (fastingSystem p) c .fastNow =
      fastingDeferAdvantage p c := by
  rw [fastingScore_deferMakeUp, fastingScore_fastNow]
  unfold fastingDeferAdvantage
  ring

/-- **Exact *rukhṣah* threshold for Ramadan fasting:**
Deferral (`.deferMakeUp`) is strictly optimal in circumstance `c` **if and only if**
the *nafs* harm-relief gain `wNafs * (burden - harmDefer)` strictly exceeds the timely
observance margin `wDin * timelyBonus`. -/
theorem ramadan_fasting_exemption_iff (p : FastingParams) (c : FastingCircumstance) :
    IsStrictOptimalRuling (fastingSystem p) c .deferMakeUp ↔
      p.wDin * p.timelyBonus < p.wNafs * (fastingBurden p c - p.harmDefer) := by
  unfold IsStrictOptimalRuling
  constructor
  · intro h
    have hlt := h .fastNow (by decide)
    have hdiff := fastingDeferAdvantage_eq p c
    unfold fastingDeferAdvantage at hdiff
    linarith
  · intro h r hr
    cases r with
    | deferMakeUp => exact absurd rfl hr
    | fastNow =>
      have hdiff := fastingDeferAdvantage_eq p c
      unfold fastingDeferAdvantage at hdiff
      linarith

/-- **Exact criterion for fasting now (`.fastNow`) to be strictly optimal:** -/
theorem ramadan_fasting_obligation_iff (p : FastingParams) (c : FastingCircumstance) :
    IsStrictOptimalRuling (fastingSystem p) c .fastNow ↔
      p.wNafs * (fastingBurden p c - p.harmDefer) < p.wDin * p.timelyBonus := by
  unfold IsStrictOptimalRuling
  constructor
  · intro h
    have hlt := h .deferMakeUp (by decide)
    have hdiff := fastingDeferAdvantage_eq p c
    unfold fastingDeferAdvantage at hdiff
    linarith
  · intro h r hr
    cases r with
    | fastNow => exact absurd rfl hr
    | deferMakeUp =>
      have hdiff := fastingDeferAdvantage_eq p c
      unfold fastingDeferAdvantage at hdiff
      linarith

/-- **Classical Ramadan Pilot Theorem (fixed weights reproduce all three uncontested rulings):**
With identical fixed projection weights `(wDin, wNafs)`, whenever healthy fasting imposes
net burden below the timeliness margin while sickness and travel impose burden above it:
1. Healthy resident: `.fastNow` is strictly optimal;
2. Sick person: `.deferMakeUp` (*rukhṣah*) is strictly optimal;
3. Traveller: `.deferMakeUp` (*rukhṣah*) is strictly optimal. -/
theorem ramadan_classical_pilot_general (p : FastingParams)
    (hHealthy : p.wNafs * (p.harmHealthy - p.harmDefer) < p.wDin * p.timelyBonus)
    (hSick : p.wDin * p.timelyBonus < p.wNafs * (p.harmSick - p.harmDefer))
    (hTravel : p.wDin * p.timelyBonus < p.wNafs * (p.harmTravel - p.harmDefer)) :
    IsStrictOptimalRuling (fastingSystem p) .healthyResident .fastNow ∧
      IsStrictOptimalRuling (fastingSystem p) .sick .deferMakeUp ∧
      IsStrictOptimalRuling (fastingSystem p) .traveller .deferMakeUp :=
  ⟨(ramadan_fasting_obligation_iff p .healthyResident).mpr hHealthy,
   (ramadan_fasting_exemption_iff p .sick).mpr hSick,
   (ramadan_fasting_exemption_iff p .traveller).mpr hTravel⟩

/-- Canonical parameter witness reproducing the classical Ramadan fasting rulings. -/
def classicalFastingWitness : FastingParams where
  wDin := 2
  wNafs := 3
  timelyBonus := 2
  harmHealthy := 1
  harmSick := 5
  harmTravel := 4
  harmDefer := 1

/-- Verified concrete witness: `classicalFastingWitness` derives `.fastNow` for the healthy
resident and `.deferMakeUp` for both the sick and the traveller under fixed weights. -/
theorem ramadan_classical_pilot_witness :
    IsStrictOptimalRuling (fastingSystem classicalFastingWitness) .healthyResident .fastNow ∧
      IsStrictOptimalRuling (fastingSystem classicalFastingWitness) .sick .deferMakeUp ∧
      IsStrictOptimalRuling (fastingSystem classicalFastingWitness) .traveller .deferMakeUp := by
  apply ramadan_classical_pilot_general
  · unfold classicalFastingWitness; norm_num
  · unfold classicalFastingWitness; norm_num
  · unfold classicalFastingWitness; norm_num

/-! ### Pilot 1B: Shortened Travel Prayer (*Qaṣr al-Ṣalāh*, Qur'an 4:101) -/

/-- Travel circumstance in the classical shortened-prayer (*qaṣr*) pilot. -/
inductive TravelCircumstance : Type
  | resident
  | traveller
  deriving DecidableEq, Repr

/-- Candidate rulings for a four-*rakʿah* obligatory prayer. -/
inductive PrayerRuling : Type
  | fullFourRakat
  | shortenedTwoRakat
  deriving DecidableEq, Repr

/-- Parameters for the classical shortened-prayer (*qaṣr*) projection system. -/
structure PrayerParams where
  wDin : ℝ
  wNafs : ℝ
  fullnessBonus : ℝ
  strainResident : ℝ
  strainTravel : ℝ
  strainShort : ℝ

/-- Travel/exposure strain on *nafs* of performing four *rakʿāt* in circumstance `c`. -/
def prayerFullStrain (p : PrayerParams) : TravelCircumstance → ℝ
  | .resident => p.strainResident
  | .traveller => p.strainTravel

/-- Five-*maqāṣid* `ProjectionSystem` for the shortened travel prayer (*qaṣr*) pilot. -/
def prayerSystem (p : PrayerParams) :
    ProjectionSystem TravelCircumstance PrayerRuling 5 where
  w j :=
    if j = Maqsid.din.toFin then p.wDin
    else if j = Maqsid.nafs.toFin then p.wNafs
    else 0
  eval j c r :=
    if j = Maqsid.din.toFin then
      match r with
      | .fullFourRakat => p.fullnessBonus
      | .shortenedTwoRakat => 0
    else if j = Maqsid.nafs.toFin then
      match r with
      | .fullFourRakat => -(prayerFullStrain p c)
      | .shortenedTwoRakat => -p.strainShort
    else 0

/-- Exact closed form for `rulingScore (prayerSystem p) c .fullFourRakat`. -/
theorem prayerScore_full (p : PrayerParams) (c : TravelCircumstance) :
    rulingScore (prayerSystem p) c .fullFourRakat =
      p.wDin * p.fullnessBonus - p.wNafs * prayerFullStrain p c := by
  unfold rulingScore prayerSystem
  rw [Fin.sum_univ_five]
  simp [Maqsid.toFin]
  ring

/-- Exact closed form for `rulingScore (prayerSystem p) c .shortenedTwoRakat`. -/
theorem prayerScore_short (p : PrayerParams) (c : TravelCircumstance) :
    rulingScore (prayerSystem p) c .shortenedTwoRakat = -(p.wNafs * p.strainShort) := by
  unfold rulingScore prayerSystem
  rw [Fin.sum_univ_five]
  simp [Maqsid.toFin]

/-- Exact score advantage of shortening (`.shortenedTwoRakat`) over full four *rakʿāt*: -/
def prayerShortenAdvantage (p : PrayerParams) (c : TravelCircumstance) : ℝ :=
  p.wNafs * (prayerFullStrain p c - p.strainShort) - p.wDin * p.fullnessBonus

theorem prayerShortenAdvantage_eq (p : PrayerParams) (c : TravelCircumstance) :
    rulingScore (prayerSystem p) c .shortenedTwoRakat -
        rulingScore (prayerSystem p) c .fullFourRakat =
      prayerShortenAdvantage p c := by
  rw [prayerScore_short, prayerScore_full]
  unfold prayerShortenAdvantage
  ring

/-- **Exact *qaṣr* threshold:** Shortening to two *rakʿāt* is strictly optimal **iff**
`wDin * fullnessBonus < wNafs * (strain - strainShort)`. -/
theorem prayer_shortening_iff (p : PrayerParams) (c : TravelCircumstance) :
    IsStrictOptimalRuling (prayerSystem p) c .shortenedTwoRakat ↔
      p.wDin * p.fullnessBonus < p.wNafs * (prayerFullStrain p c - p.strainShort) := by
  unfold IsStrictOptimalRuling
  constructor
  · intro h
    have hlt := h .fullFourRakat (by decide)
    have hdiff := prayerShortenAdvantage_eq p c
    unfold prayerShortenAdvantage at hdiff
    linarith
  · intro h r hr
    cases r with
    | shortenedTwoRakat => exact absurd rfl hr
    | fullFourRakat =>
      have hdiff := prayerShortenAdvantage_eq p c
      unfold prayerShortenAdvantage at hdiff
      linarith

/-- **Classical Shortened Prayer Pilot Theorem:** Under fixed weights `(wDin, wNafs)`,
resident prayer is strictly optimal at four *rakʿāt* while travel prayer is strictly
optimal at two *rakʿāt* (*qaṣr*). -/
theorem prayer_classical_pilot_general (p : PrayerParams)
    (hRes : p.wNafs * (p.strainResident - p.strainShort) < p.wDin * p.fullnessBonus)
    (hTrav : p.wDin * p.fullnessBonus < p.wNafs * (p.strainTravel - p.strainShort)) :
    IsStrictOptimalRuling (prayerSystem p) .resident .fullFourRakat ∧
      IsStrictOptimalRuling (prayerSystem p) .traveller .shortenedTwoRakat := by
  refine ⟨?_, (prayer_shortening_iff p .traveller).mpr hTrav⟩
  intro r hr
  cases r with
  | fullFourRakat => exact absurd rfl hr
  | shortenedTwoRakat =>
    have hdiff := prayerShortenAdvantage_eq p .resident
    unfold prayerShortenAdvantage prayerFullStrain at hdiff
    linarith

/-- Canonical parameter witness reproducing classical resident vs. travel prayer (*qaṣr*). -/
def classicalPrayerWitness : PrayerParams where
  wDin := 2
  wNafs := 3
  fullnessBonus := 2
  strainResident := 1
  strainTravel := 4
  strainShort := 1

/-- Verified concrete witness for classical *qaṣr al-ṣalāh*. -/
theorem prayer_classical_pilot_witness :
    IsStrictOptimalRuling (prayerSystem classicalPrayerWitness) .resident .fullFourRakat ∧
      IsStrictOptimalRuling (prayerSystem classicalPrayerWitness) .traveller .shortenedTwoRakat := by
  apply prayer_classical_pilot_general
  · unfold classicalPrayerWitness; norm_num
  · unfold classicalPrayerWitness; norm_num

end MaqasidPilots

/-! ## Section 2: Christian Compression — Two Great Commandments & Augustine's *Dilige* -/

section ChristianCompression

/-- Combined score of the two great commandments (Matthew 22:37–40): weighted sum of
projection `loveGod` (`w₁ > 0`) and projection `loveNeighbour` (`w₂ > 0`). -/
def twoCommandmentScore {C R : Type*} (w₁ w₂ : ℝ) (loveGod loveNeighbour : C → R → ℝ)
    (c : C) (r : R) : ℝ :=
  w₁ * loveGod c r + w₂ * loveNeighbour c r

/-- **Lossless rule-code compression onto two projections (Matthew 22:37–40):**
Suppose an `N`-precept behavioural code has total score `∑ i : Fin N, rule i c r` where
each precept `i` is a positive-slope affine function `α i * S(c, r) + β i` (`α i > 0`,
`N ≥ 1`) of the two-commandment score `S(c, r)`. Then the full `N`-rule code induces the
EXACT same ordering on candidate rulings as the two-projection compression `S(c, r)` —
"on these two commandments hang all the Law and the Prophets." -/
theorem two_commandments_compress_monotone_code {C R : Type*} {N : ℕ} (hN : 0 < N)
    (w₁ w₂ : ℝ) (loveGod loveNeighbour : C → R → ℝ)
    (α β : Fin N → ℝ) (hα : ∀ i : Fin N, 0 < α i) (c : C) (r₁ r₂ : R) :
    (∑ i : Fin N, (α i * twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₁ + β i)) ≤
      (∑ i : Fin N, (α i * twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₂ + β i)) ↔
      twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₁ ≤
        twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₂ := by
  set S₁ := twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₁
  set S₂ := twoCommandmentScore w₁ w₂ loveGod loveNeighbour c r₂
  have hA : 0 < ∑ i : Fin N, α i :=
    Finset.sum_pos (fun i _ => hα i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : ∀ S : ℝ,
      (∑ i : Fin N, (α i * S + β i)) = (∑ i : Fin N, α i) * S + (∑ i : Fin N, β i) := fun S => by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum S₁, hsum S₂]
  constructor
  · intro h
    have hmul : (∑ i : Fin N, α i) * S₁ ≤ (∑ i : Fin N, α i) * S₂ := by linarith
    exact le_of_mul_le_mul_left hmul hA
  · intro h
    have hmul : (∑ i : Fin N, α i) * S₁ ≤ (∑ i : Fin N, α i) * S₂ :=
      mul_le_mul_of_nonneg_left h hA.le
    linarith

/-- **Two projections compress a rule code without exhausting the undefined good:**
Even though two projections can losslessly compress an `N`-rule code, any finite-valued
two-projection profile `π : Fin 2 → Ω → Fin d` with `d ^ 2 < |Ω|` still cannot determine
an injective undefined good `good : Ω → β`. Directly reuses
`UndefinedGood.finite_projections_cannot_equal_good`. -/
theorem two_commandments_do_not_exhaust_good {Ω β : Type*} [Fintype Ω] {d : ℕ}
    (π : Fin 2 → Ω → Fin d) (good : Ω → β) (hInj : Function.Injective good)
    (hdim : d ^ 2 < Fintype.card Ω) :
    ¬ ∃ f : (Fin 2 → Fin d) → β, ∀ ω : Ω, f (projectionProfile π ω) = good ω :=
  finite_projections_cannot_equal_good π good hInj hdim

/-- Circumstance states in Augustine's *In epistulam Ioannis* 7.8: a fragile state where
love calls for silence/sparing vs. an urgent danger state where love calls for outcry/correction. -/
inductive AugustineCircumstance : Type
  | fragileState
  | dangerState
  deriving DecidableEq, Repr

/-- Opposite surface acts from Augustine, *In epistulam Ioannis* 7.8
(*taceas/parcas* vs. *clames/emendes*). -/
inductive AugustineAct : Type
  | restrain   -- stay silent (*taceas*) / spare (*parcas*)
  | intervene  -- cry out (*clames*) / correct (*emendes*)
  deriving DecidableEq, Repr

/-- Single-root projection system (`k = 1`, weight `wLove > 0`) for Augustine's
*Dilige, et quod vis fac* (*In epistulam Ioannis* 7.8): the same fixed root `dilectio`
evaluates how well restraint vs. intervention serves the other's good in each state. -/
def augustineSystem (wLove bRestrainFragile bInterveneFragile bRestrainDanger bInterveneDanger : ℝ) :
    ProjectionSystem AugustineCircumstance AugustineAct 1 where
  w _ := wLove
  eval _ c a :=
    match c, a with
    | .fragileState, .restrain => bRestrainFragile
    | .fragileState, .intervene => bInterveneFragile
    | .dangerState, .restrain => bRestrainDanger
    | .dangerState, .intervene => bInterveneDanger

/-- **Augustine's single fixed root (`dilectio`) strictly derives opposite surface acts
across different circumstances (`In epistulam Ioannis` 7.8):**
When `wLove > 0`, `bInterveneFragile < bRestrainFragile`, and
`bRestrainDanger < bInterveneDanger`, `.restrain` (*taceas/parcas*) is strictly optimal in
`.fragileState` while `.intervene` (*clames/emendes*) is strictly optimal in `.dangerState`. -/
theorem augustine_dilige_reversal
    {wLove bRF bIF bRD bID : ℝ} (hw : 0 < wLove)
    (hFragile : bIF < bRF) (hDanger : bRD < bID) :
    IsStrictOptimalRuling (augustineSystem wLove bRF bIF bRD bID) .fragileState .restrain ∧
      IsStrictOptimalRuling (augustineSystem wLove bRF bIF bRD bID) .dangerState .intervene := by
  constructor
  · intro a ha
    cases a with
    | restrain => exact absurd rfl ha
    | intervene =>
      unfold rulingScore augustineSystem
      simp only [Fin.sum_univ_one]
      exact mul_lt_mul_of_pos_left hFragile hw
  · intro a ha
    cases a with
    | intervene => exact absurd rfl ha
    | restrain =>
      unfold rulingScore augustineSystem
      simp only [Fin.sum_univ_one]
      exact mul_lt_mul_of_pos_left hDanger hw

/-- Concrete verified witness for Augustine's *Dilige, et quod vis fac* context reversal. -/
theorem augustine_dilige_witness :
    IsStrictOptimalRuling (augustineSystem 2 5 1 1 5) .fragileState .restrain ∧
      IsStrictOptimalRuling (augustineSystem 2 5 1 1 5) .dangerState .intervene :=
  augustine_dilige_reversal (by norm_num) (by norm_num) (by norm_num)

end ChristianCompression

/-! ## Section 3: Talmudic Minority Preservation (*Eduyot* 1:5) & *Taʿamei ha-Mitzvot* -/

section TalmudicStructures

/-- Net score of a legal archive in a shifted circumstance `c₁` when ONLY the historical
majority ruling (`scoreMaj`) was preserved (minority discarded). -/
def archiveWithoutMinority (scoreMaj : ℝ) : ℝ :=
  scoreMaj

/-- Net score of a legal archive (*Mishnah Eduyot* 1:5) that preserved the minority ruling
(`scoreMin`) alongside the majority (`scoreMaj`), at recall/activation cost `cRecall ≥ 0`:
`max scoreMaj (scoreMin - cRecall)`. -/
def archiveWithMinority (scoreMaj scoreMin cRecall : ℝ) : ℝ :=
  max scoreMaj (scoreMin - cRecall)

/-- **Preserving minority opinions never harms and strictly improves adaptation under shift
(*Mishnah Eduyot* 1:5):**
1. For all parameters, `archiveWithoutMinority ≤ archiveWithMinority`;
2. Whenever circumstances shift so that the preserved minority ruling beats the old majority
   by more than recall cost (`cRecall < scoreMin - scoreMaj`), preserving the minority
   opinion strictly outperforms discarding it! -/
theorem eduyot_minority_preservation_strictly_improves_adaptation
    (scoreMaj scoreMin cRecall : ℝ) :
    archiveWithoutMinority scoreMaj ≤ archiveWithMinority scoreMaj scoreMin cRecall ∧
      (cRecall < scoreMin - scoreMaj →
        archiveWithoutMinority scoreMaj < archiveWithMinority scoreMaj scoreMin cRecall) := by
  unfold archiveWithoutMinority archiveWithMinority
  refine ⟨le_max_left _ _, fun h => ?_⟩
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Preserving minority opinions prevents the authority-gradient trap (*Eruvin* 13b /
`AuthorityGradient`):**
Recording `m ≥ 2` opinions `opinions : Fin m → ℝ` and holding them with a shallow gradient
(`g = 0`) recovers the balanced multi-opinion structure with zero gradient bias, whereas
any positive authority gradient `g > 0` toward the majority cut `opinions 0` strictly
increases bias error whenever `opinions 0 ≠ balancedMean opinions`. -/
theorem eduyot_pluralism_prevents_authority_trap {m : ℕ} (hm : 0 < m) (opinions : Fin m → ℝ)
    {g : ℝ} (hg : 0 < g) (hdiff : opinions ⟨0, hm⟩ ≠ balancedMean opinions) :
    |authorityTarget opinions 0 - balancedMean opinions| = 0 ∧
      |authorityTarget opinions 0 - balancedMean opinions| <
        |authorityTarget opinions g - balancedMean opinions| := by
  have h0 : authorityTarget opinions 0 = balancedMean opinions :=
    shallow_gradient_recovers_structure hm opinions
  refine ⟨by rw [h0, sub_self, abs_zero], ?_⟩
  exact bias_error_strictMono_gradient hm opinions le_rfl hg hdiff

/-! ### *Taʿamei ha-Mitzvot* as Exposed Definitions (*Sanhedrin* 21b; Maimonides *Guide* III.26) -/

/-- Payoff of observing a commandment boundary at compliance cost `complianceCost ≥ 0`:
`-complianceCost`. -/
def boundaryPayoff (complianceCost : ℝ) : ℝ :=
  -complianceCost

/-- Perceived net gain from unilaterally overriding a commandment when the agent evaluates
ONLY its exposed rationale projection `exposedRisk` ("Solomon's inference"):
`complianceCost - exposedRisk`. -/
def perceivedOverrideGain (complianceCost exposedRisk : ℝ) : ℝ :=
  complianceCost - exposedRisk

/-- True net payoff of unilaterally overriding a commandment whose full protective function
toward the undefined good is `exposedRisk + unexposedRisk`:
`-(exposedRisk + unexposedRisk)`. -/
def trueOverridePayoff (exposedRisk unexposedRisk : ℝ) : ℝ :=
  -(exposedRisk + unexposedRisk)

/-- True net gain of overriding relative to keeping the boundary:
`complianceCost - (exposedRisk + unexposedRisk)`. -/
def trueOverrideGain (complianceCost exposedRisk unexposedRisk : ℝ) : ℝ :=
  trueOverridePayoff exposedRisk unexposedRisk - boundaryPayoff complianceCost

/-- **Exact *taʿam* exposure gap (*Sanhedrin* 21b; Maimonides *Guide* III.26):**
Treating an exposed rationale (`exposedRisk`) as the complete definition of a commandment
overstates the override gain by exactly the unprojected residual `unexposedRisk`. -/
theorem solomon_exposed_definition_gap (complianceCost exposedRisk unexposedRisk : ℝ) :
    perceivedOverrideGain complianceCost exposedRisk -
        trueOverrideGain complianceCost exposedRisk unexposedRisk =
      unexposedRisk := by
  unfold perceivedOverrideGain trueOverrideGain trueOverridePayoff boundaryPayoff
  ring

/-- **Exposed-rationale override trap (*Sanhedrin* 21b — King Solomon):**
Whenever `exposedRisk < complianceCost` (so the exposed rationale appears satisfied and
unilateral override looks strictly profitable) YET `complianceCost < exposedRisk + unexposedRisk`
(the unprojected protective residual exceeds the compliance margin):
1. The agent perceives a strictly positive gain from overriding (`0 < perceivedOverrideGain`);
2. The true outcome of overriding is strictly negative relative to keeping the boundary
   (`trueOverridePayoff < boundaryPayoff`);
3. In particular, even when `exposedRisk = 0` ("my heart will not turn away"), any
   `unexposedRisk > complianceCost` makes unilateral override strictly worse than keeping
   the boundary. -/
theorem exposed_rationale_override_incurs_hidden_risk
    {complianceCost exposedRisk unexposedRisk : ℝ}
    (hPerceived : exposedRisk < complianceCost)
    (hHidden : complianceCost < exposedRisk + unexposedRisk) :
    0 < perceivedOverrideGain complianceCost exposedRisk ∧
      trueOverridePayoff exposedRisk unexposedRisk < boundaryPayoff complianceCost ∧
      trueOverrideGain complianceCost exposedRisk unexposedRisk < 0 := by
  unfold perceivedOverrideGain trueOverrideGain trueOverridePayoff boundaryPayoff
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Pedagogical *taʿam* posture (Maimonides, *Guide* III.26) preserves safety:**
Understanding *taʿamei ha-mitzvot* as non-exhaustive pedagogical projections while maintaining
the boundary strictly outperforms naive exposed-definition override whenever
`complianceCost < exposedRisk + unexposedRisk`. -/
theorem pedagogical_taam_preserves_safety {complianceCost exposedRisk unexposedRisk : ℝ}
    (hHidden : complianceCost < exposedRisk + unexposedRisk) :
    trueOverridePayoff exposedRisk unexposedRisk < boundaryPayoff complianceCost := by
  unfold trueOverridePayoff boundaryPayoff
  linarith

end TalmudicStructures

end

end Unification.Anthro.Religion.ClassicalPilots
