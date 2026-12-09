# Traditions Batch 2: Comparative Religious, Philosophical, and Legal Readings in 42

This document accompanies the Traditions Batch 2 extension of the **42** corpus (`data/corpus.jsonl`), its deterministic 14-structure Catalogue Matcher trials (`FortyTwo.Catalogue.TraditionsBatch2Trials`), and its five machine-checked cross-tradition theorems (`FortyTwo.Traditions.CrossTradition`).

Every textual identification in **42** is explicitly labelled **CONJECTURE** (`ClaimStatus.conjecture` in Lean; `"epistemic_status": "CONJECTURE"` in `data/corpus.jsonl`), and every mapping from a tradition's encoded events onto a Catalogue structure's named hypotheses is explicitly labelled **JUDGEMENT** (`ClaimStatus.judgement` in Lean; `"epistemic_status": "JUDGEMENT"` in `data/traditions_batch2_readings.jsonl`). All Lean 4 proofs compile with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, and zero `native_decide` (`FortyTwo.Audit` checks **5,849 declarations**, 0 unexpected axioms).

---

## 1. Epistemic Discipline and Verified Public-Domain Provenance

Every tradition is treated respectfully on its own terms: stated precepts are modelled as low-dimensional pedagogical projections pointing toward an undefined high-dimensional good (`FortyTwo.Primitives.UndefinedGood`), never as exhaustive definitions of the tradition's spiritual, legal, or philosophical meaning.

All sources were checked and recorded in `data/licences.json` **before** ingestion; only verified worldwide Public Domain editions/translations or Public Domain classical originals are stored:

| Tradition | Passages | Primary Sources & Verified Worldwide-PD Editions | Policy Notes |
|---|---|---|---|
| **Confucian (+ Legalism contrast)** | 24 | Confucius, *Analects* (trans. James Legge, 1893, d. 1897, PG #3330); Mencius, *Works* (trans. James Legge, 1895, d. 1897, sacred-texts.com); Han Fei, *Han Feizi* (Classical Chinese original, d. 233 BCE, zh.wikisource.org) | Zero copyrighted English translation for Han Feizi: verbatim Classical Chinese in `original_excerpt`, `english_excerpt = ""`, own `analytical_gloss`. |
| **Daoist** | 20 | Laozi, *Daodejing* (*Tao Teh King*, trans. James Legge, 1891, SBE Vol. 39, d. 1897, PG #216) | Extends Daoist coverage beyond the *Zhuangzi* already evaluated in `OpaqueTrials`. |
| **Stoic** | 20 | Epictetus, *Discourses* & *Encheiridion* (trans. George Long, 1877, d. 1879, PG #10661); Marcus Aurelius, *Meditations* (*Thoughts*, trans. George Long, 1862, d. 1879, PG #15877) | Verified George Long (>145 yrs p.m.a.) on both works. |
| **Hindu Law** | 20 | *The Laws of Manu* (*Manusmṛti*, trans. Georg Bühler, 1886, SBE Vol. 25, d. 1898, sacred-texts.com) | Verified worldwide PD (>125 yrs p.m.a.). Textual *varna* hierarchies are acknowledged plainly rather than smoothed over. |
| **Norse / Germanic Law** | 20 | *Hávamál* (*The Elder Edda*, trans. Benjamin Thorpe, 1866, d. 1870, PG #14726) paired with Old Norse Codex Regius (`is.wikisource.org/wiki/Hávamál`, 13th c., PD) | Copyrighted modern *Grágás* English translations (Dennis/Foote/Perkins 1980–2000) and modern Icelandic editions (1992) were intentionally excluded. |
| **Roman Law (Twelve Tables)** | 18 | *The Laws of the Twelve Tables* (trans. Samuel Parsons Scott, *The Civil Law* Vol. I, 1932; Scott d. 1929, PD worldwide) paired with Bruns/Schoell Latin reconstruction (The Latin Library, PD) | Yale Avalon's 1961 Pharr/Coleman-Norton translation is copyrighted and was intentionally excluded. |
| **Christian Monastic Rule** | 20 | *The Rule of St. Benedict* (c. 516 CE, trans. Ernest Flagg Henderson, *Select Historical Documents of the Middle Ages*, 1892, d. 1928, English Wikisource, PD worldwide) | Project Gutenberg #50040 (Leonard Doyle, 1948, d. 1986) was intentionally skipped in favour of Henderson (1892, >95 yrs p.m.a.) for unambiguous worldwide PD. |

**Unified Corpus Totals:** `491` passages (`125` pilot + `224` literature + `142` Traditions Batch 2), deduplicating into `212` canonical formal representations (`dedup_ratio = 2.32`, **`53` cross-tradition representations**).

---

## 2. Deterministic 14-Structure Catalogue Matcher Matrix (`FortyTwo.Catalogue.TraditionsBatch2Trials`)

Running all seven traditions through the exact three-valued deterministic matcher (`FortyTwo.Catalogue.Matcher` & `tools/match_traditions_batch2.py`) yields **19 machine-certified `CertifiedReading` declarations**:

| Tradition | Matched (Proved Readings) | Refuted (Explicit Counter-Evidence) | Undetermined |
|---|---|---|---|
| **1. Confucian** | **3:** `CodeOutlivesWorld`, `ReadoutBanNoticing`, `PedagogicalProjectionLadder` | **3:** `StrictRuleNoOverride`, `OverrideWithoutCode`, `VetoWithAccountability` | 8 |
| **2. Daoist (*Daodejing*)** | **6:** `StrictRuleNoOverride`, `DebtWithRelease`, `CodeOutlivesWorld`, `ReadoutBanNoticing`, `AuthorityGradientTrap`, `PedagogicalProjectionLadder` | **1:** `EscalationHardStop` | 7 |
| **3. Stoic** | **2:** `ReadoutBanNoticing`, `PedagogicalProjectionLadder` | **3:** `StrictRuleNoOverride`, `HonourPredicate`, `VetoWithAccountability` | 9 |
| **4. Hindu Law (*Laws of Manu*)** | **2:** `DebtWithRelease`, `CodeOutlivesWorld` | **3:** `StrictRuleNoOverride`, `OverrideWithoutCode`, `VetoWithAccountability` | 9 |
| **5. Norse / Germanic (*Hávamál*)** | **1:** `HonourPredicate` | **2:** `VetoWithAccountability`, `AuthorityGradientTrap` | 11 |
| **6. Roman Law (*Twelve Tables*)** | **3:** `EnforcementRelocated`, `DebtWithRelease`, `CodeOutlivesWorld` | **3:** `StrictRuleNoOverride`, `OverrideWithoutCode`, `VetoWithAccountability` | 8 |
| **7. Christian Monastic Rule (*Rule of St. Benedict*)** | **2:** `CodeOutlivesWorld`, `PedagogicalProjectionLadder` | **4:** `StrictRuleNoOverride`, `OverrideWithoutCode`, `VetoWithAccountability`, `AuthorityGradientTrap` | 8 |

### Three Machine-Checked Matcher Discoveries
1. **Override-bearing legal/ethical traditions systematically refute `StrictRuleNoOverride` (`traditions_batch2_override_vs_strict_rule_discovery`):** Confucianism (*quan*, Mencius IV.A.17), Stoicism (*prohairesis*), Hindu Law (*āpad-dharma*, Manu Book X), the Roman Twelve Tables (Table XI.1 statutory reset), and the Rule of St. Benedict (abbot's discretion) all deterministically **refute** `StrictRuleNoOverride` because each explicitly encodes an override mechanism. By contrast, *Daodejing* diagnoses the pathologies of over-legislation directly, matching **all 5 structures** of *Zhuangzi*, Blake's *Marriage of Heaven and Hell*, and Tolstoy's *Ivan Ilyich*, plus `DebtWithRelease` (Ch. 75 & Ch. 79's left-hand tally).
2. **Benedict and the *Bhagavad Gita* converge on shallow-gradient choice (`benedict_and_gita_matcher_convergence`):** Both the *Rule of St. Benedict* and the *Bhagavad Gita* match `PedagogicalProjectionLadder` while refuting both `AuthorityGradientTrap` and `OverrideWithoutCode`.
3. **Exact polarity on `HonourPredicate` (`havamal_vs_stoic_honour_predicate_polarity`):** *Hávamál* is the first work in the Catalogue to match `HonourPredicate` directly (stateless armed self-help + indelible public *dómr*), whereas Stoicism deterministically refutes `HonourPredicate` by severing external insult from personal standing.

---

## 3. Five Machine-Checked Cross-Tradition Theorems (`FortyTwo.Traditions.CrossTradition`)

1. **`apad_dharma_rukhsah_pikuach_nefesh_unification` — One Override-in-Distress Structure Across Four Traditions:**
   Hindu *āpad-dharma* (Manu X.104), Islamic *rukhsah* / *darurah* (Qur'an 2:173), Jewish *pikuach nefesh* (Leviticus 18:5), and Confucian *quan* (Mencius IV.A.17) all instantiate the exact same full `DistressOverride` morphism: strictly dominating unoverridden compliance by `ruleCost > 0`, preserving strictly positive survival where strict compliance is fatal (`≤ 0`), and deduplicating to the **exact same SHA-256 `representation_hash`** (`befdd39077...`).
2. **`benedict_abbot_and_krishna_choice_unification` — Benedict's Abbot and Krishna's Handing-Back of Choice:**
   St. Benedict's *Rule* (Ch. 3 universal counsel including the youngest; Ch. 58 full disclosure with *"enter; if not, depart freely"*; Ch. 64 interior discretion; Ch. 73 *"least of beginnings"*) and Krishna's *Bhagavad Gita* (18.63 *"as thou wilt—then act!"*; 18.66 *"let go rites and writ duties"*) share shallow authority gradient (`g = 0`, strictly beating single-cut MSE), welfare dominance of disclosure over taboo, strictly interior optimality between rigid rule lockout (`a = 0`) and licence (`a = B`), and identical canonical hashes (`1563a40e41...` and `20599aeec0...`).
3. **`confucian_rectification_of_names_vs_taboo_guardrail` — Confucian *Zhengming* vs Guardrail Class (iii) ("Projection Mistaken for the Good"):**
   Formalizes Analects XIII.3 alongside `GuardrailClass.projectionMistakenForGood`: any finite naming projection merges distinct realities and cannot determine `UndefinedGood`; suppressing informative distinctions to preserve an unrectified name incurs strictly positive `banNoticingPenalty`; truthful disclosure strictly dominates taboo enforcement at fixed budget; the resulting cost falls monotonically and maximally on the most exposed subjects (*"the people do not know how to move hand or foot"*); and rectification replaces Class (iii) taboos with `.disclosure` or `.remove`.
4. **`stoic_dichotomy_of_control_as_readout_override` — Stoic Readout Auditing & Five-Tradition Pedagogical Ladder:**
   Models Stoic *prohairesis* (Epictetus *Encheiridion* I, V, XX, XLIX; Marcus Aurelius *Meditations* VIII.47) as revisable internal readout/override achieving strictly interior welfare, and proves exact canonical projection identity (`20599aeec0...`) uniting Epictetus *Encheiridion* XLIX, *Daodejing* Ch. 1, *Rule of St. Benedict* Ch. 73, *Bhagavad Gita* 18.66, and Pali MN 22 (Raft Sutta).
5. **`twelve_tables_manu_havamal_jubilee_unification` — Debt Ceilings, Proportionality, Illness Override, and Stateless Honour vs Statutory Reset:**
   Unites *Laws of Manu* VIII.151 (*damdupat*) with Leviticus 25 Jubilee and Hammurabi §117 (`d1b015efd5...`), *Twelve Tables* VII.9 (*talio*) with Manu VIII.126 (`681b9d6a9c...`), *Rule of St. Benedict* Ch. 36 with Qur'an 2:184–185 (`199d43fa7e...`), *Hávamál* with the stateless `HonourCulture` equilibrium, and *Twelve Tables* XI.1 popular statutory reset with `ruleDriftGap B k θ₁ θ₁ = 0`.

---

## 4. Tradition-by-Tradition Readings and Their Limits

### 4.1 Confucian Tradition (*Analects*, *Mencius*, and *Han Feizi* Legalism Contrast)

* **Sources:** Confucius, *Analects* (Legge 1893, PG #3330, 15 passages); Mencius, *Works* (Legge 1895, 6 passages); Han Fei, *Han Feizi* Ch. 6, 43, 49 (Classical Chinese original only + our own gloss, 3 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Ritual propriety (*li*) functions as a low-dimensional pedagogical projection toward humane virtue (*ren*) rather than an autonomous coercive code (Analects II.3, III.3, III.4, IV.10).
  2. *Zhengming* (rectification of names, Analects XIII.3, XII.11; Mencius I.B.8) diagnoses miscalibrated projections that corrupt punishments and paralyze civic agency—structurally matching the 42 critique of Guardrail Class (iii).
  3. Discretionary weighing (*quan*, Mencius IV.A.17 rescuing a drowning sister-in-law; Analects IX.3 adapting the linen cap to silk) embeds context-sensitive override directly inside ritual ethics, contrasting sharply with Han Feizi's Legalist demand for rank-blind, zero-override written statute (*fa*, *Youdu* Ch. 6, *Dingfa* Ch. 43, *Wudu* Ch. 49).
  4. Livelihood security precedes penal accountability (Mencius I.A.7, Analects XII.9), and the four most destitute classes hold first priority in governance (Mencius I.B.5, II.A.6, VII.B.14).
* **Where the formal reading stops:** The model does not capture the aesthetic and musical embodiment of *li*, the cosmological resonance of *Tian* (Heaven), centuries of Han–Song–Ming commentarial debate (Zhu Xi, Wang Yangming), or the lived texture of filial piety (*xiao*) and ancestor veneration across East Asian family life.

### 4.2 Daoist Tradition (*Daodejing* / *Tao Teh King*)

* **Sources:** Laozi, *Daodejing* (Legge 1891, SBE Vol. 39, PG #216, 20 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Ch. 1 (*"The Tao that can be trodden is not the enduring and unchanging Tao"*) directly articulates the gap between finite named specifications and `UndefinedGood`, deduplicating identically with Pali MN 22, Gita 18.66, Epictetus XLIX, and Benedict Ch. 73.
  2. Ch. 17, 18, 38, 57, and 58 model institutional lifecycle decay: multiplying prohibitions impoverishes subjects, breeds evasion, and turns meddling correction into distortion.
  3. Ch. 75, 77, and 79 connect extractive taxation to famine and use the debtor's left-hand tally to illustrate voluntary forbearance over harsh debt exaction; Ch. 30, 31, and 63 bound armed force strictly to reluctant necessity and prescribe exiting vengeance cycles.
* **Where the formal reading stops:** Formal political-economy structures do not capture Daoist cosmological mysticism (*wu*, *ziran*, the Uncarved Block), internal alchemy (*neidan*) and breath/longevity practices, poetic paradox, or liturgical Daoism.

### 4.3 Stoic Tradition (Epictetus & Marcus Aurelius)

* **Sources:** Epictetus, *Discourses* and *Encheiridion* (George Long 1877, PG #10661, 10 passages); Marcus Aurelius, *Meditations* (George Long 1862, PG #15877, 10 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. The dichotomy of control (*Encheiridion* I, V; *Meditations* VIII.47) acts as an internal readout/override boundary separating revisable judgement (*prohairesis*) from uncontrollable external fortune.
  2. *Encheiridion* XX and *Meditations* VI.6, VII.22 break honour-culture retaliation triggers by inserting reflective delay and refusing to mirror an aggressor's vice—deterministically refuting `HonourPredicate` under the Catalogue Matcher.
  3. Stoic cosmopolitanism (*Discourses* I.13, II.10; *Meditations* IV.4, VI.44, VI.54) grounds equal moral standing for strangers and enslaved people in shared reason, while *Meditations* I.14 states a constitutional ideal of equal law and liberty of the governed.
* **Where the formal reading stops:** Stoic physics (providential *Logos*, *pneuma*, cosmic conflagration), therapeutic spiritual exercises (*askēsis*), the tension between Marcus Aurelius's philosophical universalism and his actual imperial frontiers, and the affective depth of Epictetus's lived history as a formerly enslaved teacher lie outside the formal model.

### 4.4 Hindu Law (*Laws of Manu* / *Manusmṛti*)

* **Sources:** *The Laws of Manu* (Georg Bühler 1886, SBE Vol. 25, 20 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Book X's *āpad-dharma* (law in times of distress: X.81, X.104, X.108, X.118) plus VIII.104 (falsehood permitted to save an innocent life across all four *varnas*) and IV.176 (abandoning even lawful acts that cause harm) codify explicit survival overrides directly inside a classical legal treatise, matching *pikuach nefesh*, *rukhsah*, and *quan* on `representation_hash`.
  2. Book VIII encodes strong debt-accumulation brakes: *damdupat* capping money interest at double principal (VIII.151, matching Jubilee and Hammurabi §117), banning compound and corporal interest (VIII.153), and protecting beneficial pledges (VIII.143).
  3. Book III and Book VIII combine sacred guest hospitality (*atithi*, III.99, 105, 112), priority feeding of infants, sick, and pregnant women (III.114), royal guardianship of minors and widows (VIII.27–28), reflexive judicial accountability (VIII.15), and multi-factor sentencing (VIII.126).
* **Where the formal reading stops:** *Manusmṛti* is a deeply stratified Brahmanical *dharmaśāstra* whose rigid *varna* and gender hierarchies (visible directly in VIII.177, III.112, and X.81) are **not** endorsed by extracting its override or debt-cap morphisms; furthermore, *dharma* jurisprudence operates inside a vast commentarial tradition (Medhātithi, Kullūka, *Mitākṣarā*) and plural regional custom (*sadācāra*) that no single text exhausts.

### 4.5 Norse / Germanic Law and Custom (*Hávamál*)

* **Sources:** *Hávamál* (*The Elder Edda*, Benjamin Thorpe 1866, PG #14726, paired with Old Norse Codex Regius, 20 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Stanzas 1, 38, 76–77, and 129 capture the exact stateless `HonourPredicate` equilibrium: without central policing, armed readiness and an indelible public-audience ledger (*dómr um dauðan hvern*) anchor deterrence.
  2. Stanzas 25 and 61 depict the public law-assembly (*þing*), where poor attire never diminishes civic standing yet real sworn advocacy—not flattery—determines legal survival.
  3. Stanzas 3–4, 35, 41–42, 52, 64, 71, 75, 126–127, 134, and 137 reveal that honour culture is paired with strict hospitality to frozen travellers, measured restraint of power (*hóf*), dignity for disabled and poor community members, anti-sycophancy, and strategic refusal of petty escalation.
* **Where the formal reading stops:** Eddic gnomic poetry is not a statutory code like *Grágás* or *Gulaþingslög*; Odin's mythic voice (*Rúnatal*, *Ljóðatal*), Norse fate (*örlög*), skaldic poetics, and the procedural intricacies of Icelandic *goðar*, outlawry (*skóggangr*), and wergild (*baugatal*) exceed this poetic projection.

### 4.6 Roman Law Beyond Justinian (*The Twelve Tables*)

* **Sources:** *The Laws of the Twelve Tables* (c. 450 BCE; Samuel Parsons Scott 1932, d. 1929, PD, paired with Bruns/Schoell Latin reconstruction, 18 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Public promulgation shifts dispute resolution from kin vendetta to the Forum (`EnforcementRelocated`), pairing settlement-first tort resolution with *talio* as a proportionality ceiling (Table VII.9 / Bruns VIII.2) and accidental-homicide ram substitution (Table VII.13 / Bruns VIII.24).
  2. Table III exhibits both early statutory debt protections (uncial interest ceiling, 30-day grace, 15-lb chain cap, daily spelt ration, 60-day compromise and three Forum proclamations) and the extreme archaic failure boundary of literal body-division (*partis secanto*, III.10)—explaining why strict debt enforcement later forced abolition of *nexum* under the *Lex Poetelia Papiria* (326 BCE).
  3. Table IX bans bespoke private laws (*privilegia*) and executes bribed judges; Table VII.17 curses patrons who defraud clients (*sacer esto*); Table XI.1 builds formal statutory reset directly into constitutional law (*"Laws subsequently passed always take preference over former ones"*).
* **Where the formal reading stops:** The Twelve Tables survive only in fragmented quotations by later jurists and antiquarians (Gellius, Gaius, Cicero, Festus); archaic *patria potestas*, patrician-plebeian conflict (including Table XI.2's marriage ban), chattel slavery, and the alien exclusion in Table III.3 (*adversus hostem aeterna auctoritas*) show starkly where early Republican statute stops short of universal inclusion.

### 4.7 Christian Monastic Rule (*The Rule of St. Benedict*)

* **Sources:** *The Rule of St. Benedict* (c. 516 CE; Ernest Flagg Henderson 1892, d. 1928, English Wikisource, 20 passages).
* **What the formal reading claims (`CONJECTURE`):**
  1. Benedict engineers **built-in high-dimensional override** directly inside a written institutional rule: the abbot's discretion (*discretio*, *"mother of the virtues"*, Ch. 64) continuously tempers diet, drink, clothing, fasting, and labour for the sick (Ch. 36), aged and children (Ch. 37), heavy work (Ch. 39–40), local climate (Ch. 55), and guests (Ch. 53) so *"there may be both what the strong desire, and the weak do not flee."*
  2. Ch. 3 (summoning the whole congregation including the youngest for counsel), Ch. 58 (reading the Rule aloud three times and handing choice back freely to enter or depart), and Ch. 68 (calm upward feedback on impossible burdens) flatten the institutional authority gradient and converge directly with Krishna's handing-back of choice in the *Bhagavad Gita*.
  3. Ch. 73 explicitly disclaims completeness (*"not every just observance is decreed in this Rule... written out as the least of beginnings"*), classifying the Rule itself as a `PedagogicalProjectionLadder`.
* **Where the formal reading stops:** The formal governance model does not capture the Rule's contemplative core—the *Opus Dei* (liturgy of the hours), *lectio divina*, the twelve steps of humility (Ch. 7), stability of place (*stabilitas*), and Christological devotion (*"prefer nothing whatever to Christ"*).
