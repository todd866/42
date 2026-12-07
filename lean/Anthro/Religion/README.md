# Religious Law as Pedagogical Projections of an Undefined Good (`Unification.Anthro.Religion`)

Formalizes each tradition's own classical legal-reasoning structure — **never issuing rulings
on contested questions** — reusing `Unification.Anthro.PoliticalEconomy` (`RulesAndGood`,
`AuthorityGradient`, `RuleLifecycle`, `Tiers`). Every identification of a scriptural,
philosophical, or juristic text with a formal projection or parameter is explicitly tagged
`ClaimStatus.conjecture` and cites the tradition's own primary sources.

## Primitive and Architecture

The primitive is an **undefined good** — an object (`g₀ : Ω` or `good : Ω → β`) that the
formalism refers to without specifying its complete formula. Articulated ends such as the
five *maqāṣid al-sharīʿa* or the two great commandments enter as **pedagogical projections**
forming a curriculum toward that good, never as ontological definitions of it. Legal rulings
are derived as optimal for the fixed projections under live circumstances.

| Module | File | Main Results | Reused PE Modules |
|---|---|---|---|
| 1 | `UndefinedGood.lean` | (a) No finite projection family equals an injective undefined good (finite pigeonhole, continuous dropped-axis, and infinite-dimensional `ℕ → ℝ`); (b) each informative added projection strictly shrinks the consistent region (`consistentRegion`) and curriculum residuals without finite arrival; (c) mistaking a projection for the good itself (finger for the moon) traps the learner at high authority gradient with irreducible bias floor `δ² > 0`, whereas raft/ladder posture (`g = 0`) recovers the balanced curriculum. | `Tiers`, `RulesAndGood`, `AuthorityGradient` |
| 2 | `RulingsAndDrift.lean` | Optimal rulings shift with circumstances while projection weights remain fixed (discrete reversal and continuous multi-projection parallel-axis optimum `derivedOptimalRuling`); exact bridge from multi-projection `quadraticFit` to `RuleLifecycle.strictRuleWelfare`; frozen ruling codes decay quadratically as circumstances drift and raise informal workarounds; active interpretive override (*ijtihād* counterfactual) bounds lag forever and beats both frozen enforcement and informal workarounds. | `Tiers`, `RulesAndGood`, `RuleLifecycle` |
| 3 | `ClassicalPilots.lean` | Uncontested classical pilots (Ramadan fasting *rukhṣah* for the sick and travellers; shortened travel prayer *qaṣr al-ṣalāh*) reproduced from fixed *dīn* / *nafs* weights; Christian compressions (Matthew 22:37–40 lossless rule-code compression without exhausting the undefined good; Augustine *In epistulam Ioannis* 7.8 *Dilige, et quod vis fac* reversing surface acts across circumstances); Talmudic structures (*Mishnah Eduyot* 1:5 minority-opinion preservation; *Bavli Sanhedrin* 21b & Maimonides *Guide* III.26 *taʿamei ha-mitzvot* exposed-definition override risk). | `Tiers`, `AuthorityGradient` |

## Traditions' Sources and Epistemic Tags (`ClaimStatus.conjecture`)

All mappings between classical texts and formal structures carry `ClaimStatus.conjecture`:

* **Undefined good & pedagogical curriculum (`UndefinedGood.lean`):**
  * *Daodejing*, ch. 1 (*Dào kě dào, fēi cháng Dào*).
  * *Alagaddūpama Sutta*, Majjhima Nikāya 22 (MN 22): *kullūpamaṃ vo, bhikkhave, dhammaṃ
    desessāmi niṭṭhāraṇatthāya, no gahaṇatthāya* (the Dhamma taught as a raft: for crossing
    over, not for grasping).
  * *Śūraṅgama Sūtra* (Taishō Tripiṭaka vol. 19, no. 945, fascicle 2), finger-and-moon
    teaching to Ānanda; parallel in the *Laṅkāvatāra Sūtra* (warning against clinging to
    letter *śabda* over meaning *artha*).
  * Ludwig Wittgenstein, *Tractatus Logico-Philosophicus* (1921/1922), proposition 6.54
    (ladder thrown away after climbing).
  * Apophatic theology (*via negativa*): Pseudo-Dionysius (*De Mystica Theologia*), Moses
    Maimonides (*Guide of the Perplexed* I.50–60), Thomas Aquinas (*Summa Theologiae* I,
    q. 3, prol.), and Islamic *tanzīh* (Qur'an 42:11).
* **Interpretive override & historiographical debate (`RulingsAndDrift.lean`):**
  * Earlier scholarship (J. Schacht 1964; N. J. Coulson 1964) claimed Sunni law "closed the
    gate of *ijtihād*" (*insidād bāb al-ijtihād*) in the 4th/10th century. **W. B. Hallaq
    (1984)**, *"Was the Gate of Ijtihad Closed?"*, *IJMES* **16**(1), 3–41, doi
    `10.1017/S0020743800027598`, overturned that thesis from primary *uṣūl al-fiqh* and
    *fatwā* sources, showing *ijtihād* continued in theory and practice. Module 2 formalizes
    the *structural counterfactual* of removing formal override, not a historical claim that
    Islamic jurisprudence froze.
* **Classical pilots & cross-tradition compressions (`ClassicalPilots.lean`):**
  * Five *ḍarūriyyāt* (*dīn, nafs, ʿaql, nasl, māl*): Abū Ḥāmid al-Ghazālī (*al-Mustaṣfā min
    ʿilm al-uṣūl*) and Abū Isḥāq al-Shāṭibī (*al-Muwāfaqāt fī uṣūl al-sharīʿa*).
  * Ramadan fasting exemption (*rukhṣah*, Qur'an 2:184–185; maxim *al-mashaqqah tajlibu
    al-taysīr*) and shortened travel prayer (*qaṣr al-ṣalāh*, Qur'an 4:101).
  * Two great commandments (Matthew 22:37–40; Deut 6:5; Lev 19:18) and Augustine, *In
    epistulam Ioannis ad Parthos tractatus* 7.8 (*"Dilige, et quod vis fac: sive taceas,
    dilectione taceas; sive clames, dilectione clames; sive emendes, dilectione emendes;
    sive parcas, dilectione parcas"*).
  * Talmudic minority preservation (*Mishnah Eduyot* 1:5; *Bavli Eruvin* 13b) and *taʿamei
    ha-mitzvot* as exposed definitions (*Bavli Sanhedrin* 21b, King Solomon on Deut
    17:16–17; Maimonides, *Guide of the Perplexed* III.26).

## Verification

* **Lean 4 axiom audit** (`lean/FortyTwoAudit.lean`, `bash lean/verify.sh`): **382**
  declarations (**125** theorems), standard axioms only (`[propext, Classical.choice,
  Quot.sound]`), zero `sorry`, zero `native_decide`, zero custom axioms.
* **Rust mirror & Lean golden vectors** (`rust/religion-objectives/`): **20** exact
  rational golden vectors exported directly from Lean 4 (`scripts/export_lean_goldens.lean`)
  with proved `ℚ → ℝ` cast lemmas and verified bit-for-bit by `cargo test -p
  religion-objectives`.
