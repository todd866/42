# 42 Structure Catalogue and Deterministic Matcher for Opaque Works

Every textual identification in this catalogue is explicitly labelled **CONJECTURE** (`ClaimStatus.conjecture` in Lean; `identification_status: "CONJECTURE"` in `data/readings.jsonl`), and every interpretive mapping from a work's events onto a structure's named hypotheses is explicitly labelled **JUDGEMENT** (`ClaimStatus.judgement` in Lean; `epistemic_status: "JUDGEMENT"` on every mapping and every individual hypothesis binding). All Lean proofs compile with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero `native_decide` (`FortyTwo.Audit` checks **2,813 declarations**, 0 unexpected axioms).

---

## 1. Intellectual Lineage and What Lean Adds

This catalogue builds directly on a century-long structuralist lineage for identifying recurring forms beneath disparate surface narratives:

1. **Vladimir Propp (1928), *Morfologiya skazki* (*Morphology of the Folktale*, trans. Laurence Scott 1958; 2nd ed. 1968):** demonstrated that Russian wonder tales decompose into 31 sequential narrative functions and 7 dramatis personae, showing that surface characters change while underlying structural roles recur.
2. **Claude Lévi-Strauss (1955), *"The Structural Study of Myth"*, *Journal of American Folklore* 68(270), 428–444:** moved beyond linear sequence to paradigmatic bundles of relations (*mythemes*) arranged in synchronic columns so structural oppositions and mediations become visible across mythic variants.
3. **Hans-Jörg Uther (2004), *The Types of International Folktales: A Classification and Bibliography* (FF Communications 284–286, Helsinki — the Aarne-Thompson-Uther / ATU index):** organized cross-cultural narrative recurrence into a numbered comparative taxonomy.

**What Lean adds: checkable readings.**
Propp, Lévi-Strauss, and the ATU index give us taxonomies and structural grammars, but none provides a machine-checked inference step from explicit assumptions to deductive consequences. In **42**:

* **Catalogue (`FortyTwo.Catalogue.Structures`):** each of the 14 reusable structures from political economy, honour swarm, guardrails, religious/legal corpus, and literature is a formal Lean `structure` with **explicit named hypotheses** and a **machine-checked `conclusions` theorem**.
* **Reading (`FortyTwo.Catalogue.Matcher.CertifiedReading`):** a reading is the pair:
  $$\text{Reading} = (\underbrace{\text{Interpretive mapping onto named hypotheses}}_{\text{JUDGEMENT}}) + (\underbrace{\text{Lean proof that conclusions follow}}_{\text{PROVED}})$$
  Stored in `data/readings.jsonl` with every hypothesis binding exposed, so if two readers disagree about an opaque work, **the disagreement locates on a specific named hypothesis** (`disagreement_on_named_hypothesis_breaks_match`) rather than conflating textual interpretation with mathematical implication.
* **Deterministic Matcher (`FortyTwo.Catalogue.Matcher` & `tools/catalogue_matcher.py`):** given any work's encoded event list (`data/opaque_works.jsonl`), tests every catalogue structure deterministically and reports, for every named hypothesis, whether it **holds**, **fails** (explicitly contradicted by the text), or is **undetermined** (the text is silent).

---

## 2. The 14 Catalogue Structures (`FortyTwo.Catalogue.Structures`)

| # | Structure | Domain | Named Hypotheses | Proved Conclusions (`*.conclusions`) |
|---|---|---|---|---|
| 1 | `StrictRuleNoOverride` | Political Economy / Literature | `h_finite_code_enforced`, `h_override_removed`, `h_moral_complexity_exceeds_code` | Merges distinct states; cannot determine `UndefinedGood`; caps behaviours & futures at `≤ k < \|X\|`; collapses welfare `< 0` at `a = 0`, strictly below interior optimum. |
| 2 | `EnforcementRelocated` | Political Economy / Literature | `h_enforcement_tier_shifted`, `h_demand_conserved`, `h_tier_violence_ordered` | Conserves total demand coverage across tiers; reveals embodied violence as lower-tier surge; exact violence delta `e_state * (κ * v_lower - v_state)`. |
| 3 | `DebtWithRelease` | Political Economy / Corpus / Literature | `h_debt_quantified`, `h_periodic_or_hardship_release`, `h_unreset_accumulation_ruin` | Periodic reset bounds drift uniformly and keeps welfare `> 0` forever while unreset enforcement eventually goes `< 0`; hardship waiver strictly raises debtor livelihood under shock. |
| 4 | `Scapegoat` | Political Economy / Guardrails | `h_visible_stigmatised_group`, `h_necessary_function_or_crisis`, `h_disproportionate_burden` | Visible stigmatised caste bears maximum individual loss and disproportionate share `> 1 / \|pop\|`; purging the caste without removing demand conserves burden across remaining tiers. |
| 5 | `CodeOutlivesWorld` | Political Economy / Literature | `h_archaic_code_preserved`, `h_world_condition_drifted`, `h_informal_workaround_or_reset` | Exact quadratic drift gap `k² B² (θ₁ - θ₀)² / (1 + k) > 0`; informal override improves welfare in the grease regime; formal reset eliminates the gap (`= 0`). |
| 6 | `HonourPredicate` | Political Economy / Literature | `h_weak_central_enforcement`, `h_public_audience_monitors`, `h_yield_destroys_standing` | Without reliable central enforcement, rational agents remain in `.honour` regardless of legitimacy; any publicly observed yield breaks `IsHonourable` at every belief level; unobserved private exception preserves it. |
| 7 | `OverrideWithoutCode` | Political Economy / Literature | `h_coercive_authority_active`, `h_rules_opaque_or_secret`, `h_compliance_unrewarded` | Arbitrary power (`a = B`) collapses welfare `< 0` symmetrically to `a = 0`; every compliance effort lowers payoff with zero hazard reduction; secret verdicts are unlearnable by any observation-based strategy. |
| 8 | `VoluntarySignalVsMandate` | Political Economy / Guardrails | `h_costly_signal_displayed`, `h_signal_mandated_uniformly`, `h_cost_externalized_to_subjects` | Voluntary signal separates types inside `(B/cLow, B/cHigh)`; mandating uniform signal destroys separation and externalizes positive cost onto subjects, driving social welfare below authority payoff. |
| 9 | `VetoWithAccountability` | Swarm / Literature | `h_individual_verdict_issued`, `h_delegated_with_deniability`, `h_audit_or_accountability` | Individual verdicts route to commander; plausible deniability incentivizes skipping socially optimal veto; full accountability (`liabilityShare = 1`) paired with `AppendOnlyLog` aligns incentives. |
| 10 | `ReadoutBanNoticing` | Swarm / Guardrails | `h_informative_feature_suppressed`, `h_capability_or_truth_degraded` | Suppressing an informative correlated feature strictly increases MSE (`banNoticingPenalty > 0`); expanding readout dimension weakly lowers the uncensored error floor. |
| 11 | `AuthorityGradientTrap` | Swarm / Political Economy / Literature | `h_steep_authority_gradient`, `h_single_cut_biases_judgement` | Steep gradient traps learners within `ε` of one official cut; shallow gradient (`g = 0`) recovers balanced mean; multi-cut estimation strictly dominates single-cut MSE. |
| 12 | `EscalationHardStop` | Guardrails | `h_silent_catastrophic_irreversible`, `h_ex_post_redress_impossible` | Hard stop is justified iff all 4 escalation conditions hold (1 of 16 profiles); ex-post deterrence is `0` and uncompensated harm exceeds restitution cap and blocking cost. |
| 13 | `DisclosureOverTaboo` | Guardrails | `h_honest_disclosure_with_choice`, `h_liability_shield_blocks_good` | Disclosure with logged choice weakly dominates taboo on welfare; deployer liability shields block socially beneficial acts until logged user risk assumption realigns incentives. |
| 14 | `PedagogicalProjectionLadder` | Corpus / Primitives | `h_finite_teaching_as_raft`, `h_attachment_to_form_rejected` | No finite projection curriculum equals `UndefinedGood`, yet each separating projection strictly shrinks the consistent region (convergence toward without arrival). |

---

## 3. Trial Results on Five Deliberately Opaque Public-Domain Works

All five sources are verified Public Domain and recorded with exact URLs, publication/translation years, and SHA-256 hashes in `data/licences.json`. Every matched theme below is backed by a Lean `CertifiedReading` in `FortyTwo.Catalogue.OpaqueTrials` and a content-addressed corpus record in `data/readings.jsonl`.

### Match Matrix Summary (5 Works × 14 Structures)

| Work (Public Domain) | Matched (Proved Readings) | Refuted (Explicit Counter-Evidence) | Undetermined (Matcher Found Nothing) |
|---|---|---|---|
| **1. Kafka, *Der Process*** (1925 German original, PG #69327) | **3:** `OverrideWithoutCode`, `ReadoutBanNoticing`, `AuthorityGradientTrap` | **4:** `StrictRuleNoOverride`, `DebtWithRelease`, `VetoWithAccountability`, `DisclosureOverTaboo` | **7:** `EnforcementRelocated`, `Scapegoat`, `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`, `EscalationHardStop`, `PedagogicalProjectionLadder` |
| **2. Kafka, *Vor dem Gesetz*** (1915/1925 German original, PG #69327) | **2:** `OverrideWithoutCode`, `AuthorityGradientTrap` | **2:** `StrictRuleNoOverride`, `DisclosureOverTaboo` | **10:** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `ReadoutBanNoticing`, `EscalationHardStop`, `PedagogicalProjectionLadder` |
| **3. Book of Revelation** (World English Bible, PD) | **5:** `StrictRuleNoOverride`, `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `VoluntarySignalVsMandate` | **3:** `HonourPredicate`, `OverrideWithoutCode`, `VetoWithAccountability` | **6:** `CodeOutlivesWorld`, `ReadoutBanNoticing`, `AuthorityGradientTrap`, `EscalationHardStop`, `DisclosureOverTaboo`, `PedagogicalProjectionLadder` |
| **4. Zhuangzi** (*The Writings of Kwang-dze*, James Legge 1891, SBE Vols. 39–40, PD) | **5:** `StrictRuleNoOverride`, `CodeOutlivesWorld`, `ReadoutBanNoticing`, `AuthorityGradientTrap`, `PedagogicalProjectionLadder` | **1:** `EscalationHardStop` | **8:** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `DisclosureOverTaboo` |
| **5. William Blake, *The Marriage of Heaven and Hell*** (1790–1793, PG #45315, PD) | **5:** `StrictRuleNoOverride`, `CodeOutlivesWorld`, `ReadoutBanNoticing`, `AuthorityGradientTrap`, `PedagogicalProjectionLadder` | **1:** `DisclosureOverTaboo` | **8:** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `EscalationHardStop` |

### Cross-Work Structural Discovery (`opaque_trials_cross_work_discovery`)

Running the same deterministic matcher across five famously opaque works surfaces two sharp structural findings proved directly in Lean:

1. **Zhuangzi (3rd c. BCE China) and William Blake's *The Marriage of Heaven and Hell* (1790–1793 London) match the exact same five structures** (`StrictRuleNoOverride`, `CodeOutlivesWorld`, `ReadoutBanNoticing`, `AuthorityGradientTrap`, `PedagogicalProjectionLadder`) — converging independently on the critique of frozen archaic codes, narrow-aperture perception, sectarian single-cut authority, and treating finite words/myths as provisional rafts rather than final reality.
2. **Kafka (*Der Process*, *Vor dem Gesetz*) and the Book of Revelation sit at exact opposite poles on law legibility:** Kafka matches `OverrideWithoutCode` and refutes `StrictRuleNoOverride` (arbitrary coercion without legible statute), whereas Revelation matches `StrictRuleNoOverride` (the Beast's rigid uniform commercial mark) and refutes `OverrideWithoutCode` (sovereign final judgement is conducted directly from open books recording deeds, Rev 20:12).

---

### Trial 1: Franz Kafka, *Der Process* (1925 German Original)
* **Licence:** Public Domain, 1925 German original via Project Gutenberg #69327 (`source_sha256`: `d4ae174d81c558cf4591b4c016c62e360614fcad6ad559d4d051aab5665a82b4`). Zero English translation stored; verbatim German only.
* **Proved Readings (CONJECTURE identifications; JUDGEMENT mappings):**
  1. **`OverrideWithoutCode`** (`derProcess_reading_overrideWithoutCode`):
     * `h_coercive_authority_active` ← `dp_ev1`, `dp_ev4` (arrest and quarry execution)
     * `h_rules_opaque_or_secret` ← `dp_ev1`, `dp_ev2` (unnamed charge; obscene law books; sealed files)
     * `h_compliance_unrewarded` ← `dp_ev3` (Huld's petitions & Titorelli's painted acquittals never achieve real acquittal)
  2. **`ReadoutBanNoticing`** (`derProcess_reading_readoutBanNoticing`):
     * `h_informative_feature_suppressed` ← `dp_ev2` (indictment and statutes concealed from accused)
     * `h_capability_or_truth_degraded` ← `dp_ev2` (Josef K. cannot construct a relevant defence)
  3. **`AuthorityGradientTrap`** (`derProcess_reading_authorityGradientTrap`):
     * `h_steep_authority_gradient` ← `dp_ev3` (unreachable upper court hierarchy)
     * `h_single_cut_biases_judgement` ← `dp_ev3` (Huld's and Titorelli's closed lore traps inquiry inside court framing)
* **Refuted:** `StrictRuleNoOverride` (fails `h_finite_code_enforced`), `DebtWithRelease` (fails `h_periodic_or_hardship_release`), `VetoWithAccountability` (holds individual verdict + deniability, but fails `h_audit_or_accountability`), `DisclosureOverTaboo` (fails `h_honest_disclosure_with_choice`).
* **Where the matcher found nothing (`undetermined`):** `EnforcementRelocated`, `Scapegoat`, `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`, `EscalationHardStop`, `PedagogicalProjectionLadder`.
* **Where the formal reading stops:** the matcher captures the institutional opacity and compliance futility, not Kafka's dark comedy, eroticized attic courts, or Josef K.'s ambiguous inner shame (*"es war, als sollte die Scham ihn überleben"*).

### Trial 2: Franz Kafka, *Vor dem Gesetz* (1915/1925 German Original)
* **Licence:** Public Domain, 1915/1925 German original embedded in *Der Process* Ch. 9 (*Im Dom*), Project Gutenberg #69327. Zero English translation stored.
* **Proved Readings:**
  1. **`OverrideWithoutCode`** (`vorDemGesetz_reading_overrideWithoutCode`):
     * `h_coercive_authority_active` ← `vdg_ev1` (doorkeeper's prohibition and threatened hierarchy of mightier guards)
     * `h_rules_opaque_or_secret` ← `vdg_ev1`, `vdg_ev3` (unstated admission criteria; door revealed at death as private to him alone)
     * `h_compliance_unrewarded` ← `vdg_ev2` (*"Ich nehme es nur an, damit du nicht glaubst, etwas versäumt zu haben"*)
  2. **`AuthorityGradientTrap`** (`vorDemGesetz_reading_authorityGradientTrap`):
     * `h_steep_authority_gradient` ← `vdg_ev1` (graded halls of increasingly formidable doorkeepers)
     * `h_single_cut_biases_judgement` ← `vdg_ev3` (the priest's *"Die Schrift ist unveränderlich"* exegesis)
* **Disagreement Localization (`vorDemGesetz_disagreement_localizes_on_compliance`):** a critic who reads the open gate (*"Da das Tor zum Gesetz offensteht wie immer"*) as showing the man could have entered by bold initiative contests specifically `h_compliance_unrewarded`. Appending that single counter-event deterministically flips `OverrideWithoutCode` from `.matched` to `.refuted`, isolating the debate cleanly onto that named hypothesis.
* **Refuted:** `StrictRuleNoOverride`, `DisclosureOverTaboo`.
* **Where the matcher found nothing (`undetermined` — 10 of 14 structures):** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `CodeOutlivesWorld`, `HonourPredicate`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `ReadoutBanNoticing`, `EscalationHardStop`, `PedagogicalProjectionLadder`.
* **Where the formal reading stops:** the eerie radiance shining from the door in the dying man's darkness (*"einen Glanz, der unverlöschlich aus der Türe des Gesetzes bricht"*) and the irreducibly paradoxical singularity of *"nur für dich bestimmt"*.

### Trial 3: Book of Revelation (World English Bible)
* **Licence:** Public Domain (World English Bible, verified `translation_note == "Public Domain"` via `bible-api.com/?translation=web`).
* **Proved Readings:**
  1. **`StrictRuleNoOverride`** (`revelation_reading_strictRuleNoOverride`): `h_finite_code_enforced` (`rev_ev2`, Rev 13:16–17), `h_override_removed` (`rev_ev2`), `h_moral_complexity_exceeds_code` (`rev_ev3`, Rev 18:13 *"people's bodies and souls"*).
  2. **`EnforcementRelocated`** (`revelation_reading_enforcementRelocated`): `h_enforcement_tier_shifted`, `h_demand_conserved`, `h_tier_violence_ordered` (`rev_ev1`, Rev 6:9–10 — martyrs' blood vengeance relocated to the heavenly tribunal).
  3. **`DebtWithRelease`** (`revelation_reading_debtWithRelease`): `h_debt_quantified` (`rev_ev3`), `h_periodic_or_hardship_release` (`rev_ev5`, Rev 21:1–5 *"Behold, I am making all things new"*), `h_unreset_accumulation_ruin` (`rev_ev3`, fall of Babylon).
  4. **`Scapegoat`** (`revelation_reading_scapegoat`): `h_visible_stigmatised_group` (`rev_ev1`), `h_necessary_function_or_crisis` (`rev_ev1`), `h_disproportionate_burden` (`rev_ev1`, `rev_ev3` — blood of prophets and saints).
  5. **`VoluntarySignalVsMandate`** (`revelation_reading_voluntarySignalVsMandate`): `h_costly_signal_displayed`, `h_signal_mandated_uniformly`, `h_cost_externalized_to_subjects` (`rev_ev2`, Rev 13:16–17 — uniform mark mandated on all small and great, barring non-compliant subjects from buying or selling).
* **Refuted:** `HonourPredicate` (fails `h_weak_central_enforcement` — sovereign divine judge affirmed), `OverrideWithoutCode` (fails `h_rules_opaque_or_secret` — judgement from open books, Rev 20:12), `VetoWithAccountability` (holds individual verdict + audit log, fails `h_delegated_with_deniability` — direct throne adjudication).
* **Where the matcher found nothing (`undetermined`):** `CodeOutlivesWorld` (drifted world and reset hold, but `h_archaic_code_preserved` is undetermined), `ReadoutBanNoticing`, `AuthorityGradientTrap`, `EscalationHardStop`, `DisclosureOverTaboo`, `PedagogicalProjectionLadder`.
* **Where the formal reading stops:** apocalyptic liturgy, seven-fold numerology, first-century Roman imperial politics, and Christological worship.

### Trial 4: Zhuangzi (*The Writings of Kwang-dze*, James Legge 1891)
* **Licence:** Public Domain, translated by James Legge (1891), *The Sacred Books of the East* Vols. 39 & 40 (Internet Archive `sacredbookschin00legggoog` SHA-256 `7941859c...`, `sacredbooksofchi028287mbp` SHA-256 `5afef2bd...`).
* **Proved Readings:**
  1. **`StrictRuleNoOverride`** (`zhuangzi_reading_strictRuleNoOverride`): `h_finite_code_enforced` (`zz_ev2`, Book X hook-thief vs state-thief), `h_override_removed` (`zz_ev2`), `h_moral_complexity_exceeds_code` (`zz_ev1`, Book III Cook Ting).
  2. **`CodeOutlivesWorld`** (`zhuangzi_reading_codeOutlivesWorld`): `h_archaic_code_preserved`, `h_world_condition_drifted`, `h_informal_workaround_or_reset` (`zz_ev3`, Book XIII Wheelwright Phien's *"dregs and sediments"* & Book XIV ritual *grass-dogs*).
  3. **`ReadoutBanNoticing`** (`zhuangzi_reading_readoutBanNoticing`): `h_informative_feature_suppressed`, `h_capability_or_truth_degraded` (`zz_ev4`, Book XVII *Autumn Floods* frog-in-the-well).
  4. **`AuthorityGradientTrap`** (`zhuangzi_reading_authorityGradientTrap`): `h_steep_authority_gradient`, `h_single_cut_biases_judgement` (`zz_ev2`, Books X–XI princely gates and rival Confucian/Mohist schools).
  5. **`PedagogicalProjectionLadder`** (`zhuangzi_reading_pedagogicalProjectionLadder`): `h_finite_teaching_as_raft`, `h_attachment_to_form_rejected` (`zz_ev5`, Book XXVI fishing-stakes, hare-snares, and forgetting words once ideas are grasped).
* **Refuted:** `EscalationHardStop` (fails `h_silent_catastrophic_irreversible`).
* **Where the matcher found nothing (`undetermined` — 8 of 14 structures):** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `DisclosureOverTaboo`.
* **Where the formal reading stops:** Zhuangzi's comic surrealism, playful etymologies, the ontological vertigo of the Butterfly Dream (Book II), and Daoist *wu-wei* spontaneity.

### Trial 5: William Blake, *The Marriage of Heaven and Hell* (1790–1793)
* **Licence:** Public Domain, 1790–1793 English original via Project Gutenberg #45315 (`source_sha256`: `7337c26b7069423556ee5ee6637b39f19990779bb63645e3199df61d10e0db71`).
* **Proved Readings:**
  1. **`StrictRuleNoOverride`** (`blake_reading_strictRuleNoOverride`): `h_finite_code_enforced` (`mhh_ev2`, Plate 24 *"One law for the lion and ox is Oppression"*), `h_override_removed` (`mhh_ev2`, Plate 8 *"Prisons are built with stones of law"*), `h_moral_complexity_exceeds_code` (`mhh_ev1`, Plate 3 contraries).
  2. **`CodeOutlivesWorld`** (`blake_reading_codeOutlivesWorld`): `h_archaic_code_preserved`, `h_world_condition_drifted`, `h_informal_workaround_or_reset` (`mhh_ev3`, Plate 11 Priesthood freezing poetic tales into static commands).
  3. **`ReadoutBanNoticing`** (`blake_reading_readoutBanNoticing`): `h_informative_feature_suppressed`, `h_capability_or_truth_degraded` (`mhh_ev4`, Plate 14 *"narrow chinks of his cavern"* vs cleansed doors of perception).
  4. **`AuthorityGradientTrap`** (`blake_reading_authorityGradientTrap`): `h_steep_authority_gradient` (`mhh_ev3`, Plate 11), `h_single_cut_biases_judgement` (`mhh_ev1`, Plate 3).
  5. **`PedagogicalProjectionLadder`** (`blake_reading_pedagogicalProjectionLadder`): `h_finite_teaching_as_raft`, `h_attachment_to_form_rejected` (`mhh_ev3`, Plate 11 ancient poetic figures vs reified external deities).
* **Refuted:** `DisclosureOverTaboo` (fails `h_honest_disclosure_with_choice`).
* **Where the matcher found nothing (`undetermined` — 8 of 14 structures):** `EnforcementRelocated`, `DebtWithRelease`, `Scapegoat`, `HonourPredicate`, `OverrideWithoutCode`, `VoluntarySignalVsMandate`, `VetoWithAccountability`, `EscalationHardStop`.
* **Where the formal reading stops:** Blake's illuminated relief-etching art, his satire of Emanuel Swedenborg, and the visionary energy of *A Song of Liberty*.
