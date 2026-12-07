# Prior Art: Formalizing Law, Norms, and Metaphysics

This note situates **42** alongside five major lines of prior work in formalizing statutory law, normative reasoning, and philosophical arguments, and states plainly what 42 adds that they do not address.

---

## 1. Catala (Merigoux, Chataing & Protzenko 2021)

* **Citation:** D. Merigoux, N. Chataing, and J. Protzenko (2021), *"Catala: A Programming Language for the Law,"* Proceedings of the ACM on Programming Languages (PACMPL) **5** (ICFP 2021), Article 77/115, doi [`10.1145/3473582`](https://doi.org/10.1145/3473582).
* **What it does:** A literate, domain-specific functional programming language built around prioritized default logic so lawyers and programmers can translate statutory algorithms (tax codes, family benefits) section-by-section alongside the authoritative text. Core compilation steps are formally verified in F\*, and real-world encodings of French family benefits and US Internal Revenue Code Section 121 uncovered bugs in official legacy implementations.
* **Scope and limit:** Catala assumes the statutory text is the ground truth to be faithfully compiled into an executable decision procedure. It does not ask whether the rule itself mistakes a low-dimensional projection for an undefined high-dimensional good, nor does it model the game-theoretic welfare cost of enforcing rules without override.

---

## 2. Deontic Logic and Computational Metaphysics in Isabelle/HOL (Benzmüller et al.)

* **Foundational deontic logic:** G. H. von Wright (1951), *"Deontic Logic,"* *Mind* **60**(237), 1–15, introduced modal operators for obligation ($\mathsf{O}$), permission ($\mathsf{P}$), and prohibition ($\mathsf{F}$), later expanded into dyadic and defeasible deontic logics to handle contrary-to-duty obligations and contextual exceptions.
* **Gödel's ontological argument in Isabelle/HOL:** C. Benzmüller and B. Woltzenlogel Paleo (2014), *"Automating Gödel's Ontological Proof of God's Existence with Higher-order Automated Theorem Provers,"* in *ECAI 2014* (Frontiers in Artificial Intelligence and Applications, Vol. 263, IOS Press), pp. 93–98, doi [`10.3233/978-1-61499-419-0-93`](https://doi.org/10.3233/978-1-61499-419-0-93). Using shallow semantical embeddings of quantified modal logic into Classical Higher-Order Logic (Isabelle/HOL, LEO-II, Satallax, Nitpick), they machine-verified Dana Scott's variant of Gödel's ontological proof, checked axiom consistency, and formally confirmed modal collapse ($\varphi \to \Box \varphi$).
* **LogiKEy, deontic ethics, and Kantian formalizations:**
  * C. Benzmüller, X. Parent, and L. van der Torre (2020), *"Designing Normative Theories for Ethical and Legal Reasoning: LogiKEy Framework, Methodology, and Tool Support,"* *Artificial Intelligence* **287**, 103348, doi [`10.1016/j.artint.2020.103348`](https://doi.org/10.1016/j.artint.2020.103348).
  * D. Fuenmayor and C. Benzmüller (2018), *"Formalisation and Evaluation of Alan Gewirth's Proof for the Principle of Generic Consistency in Isabelle/HOL,"* *Archive of Formal Proofs* (and Kantian categorical-imperative formalizations built on the same LogiKEy Dyadic Deontic Logic infrastructure, e.g. L. Singh (2022), *"Automated Kantian Ethics: A Faithful Implementation,"* *KI 2022*, doi [`10.1007/978-3-031-15791-2_16`](https://doi.org/10.1007/978-3-031-15791-2_16)).
* **Scope and limit:** Benzmüller's programme proves deductive validity, consistency, and modal consequences of explicit axiomatic ethical/metaphysical systems. Its object of study is logical entailment from stated axioms (e.g. a Kantian maxim test or Gödel's positive-property axioms). It does not model the good as an *undefinable* high-dimensional object approached via finite projections, nor does it prove welfare dominance or incidence theorems across AI guardrail regimes.

---

## 3. LegalRuleML (OASIS Standard)

* **Citation:** OASIS LegalRuleML Core Specification Version 1.0 (approved as an OASIS Standard in 2021; committee specifications developed by M. Palmirani, G. Governatori, T. Athan, H. Boley, A. Paschke, and A. Wyner).
* **What it does:** An XML rule-interchange standard extending RuleML for legal norms. It represents deontic operators (obligations, permissions, prohibitions, rights), defeasible rule priorities, temporal applicability, legal jurisdiction, and explicit isomorphism links back to textual provisions.
* **Scope and limit:** LegalRuleML is a standardized markup and interchange vocabulary for legal rules and defeasibility metadata. It is neither a theorem-proving environment nor an economic/game-theoretic analysis of why specific overrides exist or what happens when a rule is enforced strictly without override.

---

## 4. Akoma Ntoso (OASIS LegalDocML Standard)

* **Citation:** OASIS Akoma Ntoso Version 1.0 (LegalDocML Technical Committee, approved as an OASIS Standard in 2018; led by M. Palmirani and F. Vitali).
* **What it does:** An international XML schema for the structural, bibliographic, and lifecycle representation of parliamentary, legislative, and judicial documents (acts, bills, debates, judgments, amendments, and versioned identifiers).
* **Scope and limit:** Akoma Ntoso solves *document architecture, provenance, and structural citation* for legal texts. It explicitly stops short of formalizing normative semantics, mathematical equilibria, or cross-tradition conceptual equivalence.

---

## 5. Blawx (Jason Morris)

* **Citation:** J. Morris (2021), *"Constraint Answer Set Programming as a Tool to Improve Legislative Drafting: A Rules as Code Experiment,"* in *ICAIL '21: Proceedings of the 18th International Conference on Artificial Intelligence and Law*, pp. 262–263, ACM; open-source Rules-as-Code platform Blawx (`https://www.blawx.com/`).
* **What it does:** Combines a visual block-based authoring interface (Google Blockly) with the goal-directed constraint answer set programming engine `s(CASP)` so lawyers and policy drafters can encode statutory provisions, query edge cases, and obtain human-readable natural-language explanations of rule derivations.
* **Scope and limit:** Like Catala and LegalRuleML, Blawx focuses on faithful execution and explainability of human-authored statutory rules ("Rules as Code"). It treats statutes as specifications to be executed and checked for drafting ambiguity, rather than studying the ontological gap between finite rules and high-dimensional human welfare.

---

## 6. What 42 Does That None of These Do

The systems above solve three real and complementary problems: **document structure** (Akoma Ntoso), **executable/defeasible statutory encoding** (Catala, LegalRuleML, Blawx), and **logical consistency of axiomatic ethics and metaphysics** (deontic logic, Benzmüller's LogiKEy in Isabelle/HOL). **42** addresses four distinct questions that sit outside their scope:

1. **Objectives as projections of an undefined good (not axiomatic definitions).** Rather than defining "the good" inside a finite axiom set or treating a statute as ground truth, 42 formalizes an *unspecified* high-dimensional good (`FortyTwo.Primitives.UndefinedGood`) and proves that no finite rule or finite family of projections equals it (`low_dim_rule_cannot_determine_good`, `finite_projections_cannot_equal_good`), while each added projection narrows the consistent region as a pedagogical curriculum (`curriculum_step_strict_shrink`). Across religious and legal traditions, stated precepts (e.g., *maqasid*, the two great commandments, the raft parable, Jubilee/shmita, Hammurabi's debt overrides) are encoded as *projections plus circumstance-triggered overrides* rather than closed definitions.
2. **An explicit ontology of AI guardrails.** Instead of treating every refusal rule as an opaque safety constraint, 42 classifies any rule `R` applied to an agent's outputs into five ontological classes (`FortyTwo.Guardrails.GuardrailClass`): (i) justified hard stop under the four-condition escalation contract (silent + catastrophic + low-dimensional + irreversible), (ii) disclosure with tamper-evident append-only logging, (iii) projection mistaken for the good (the "banning noticing" taboo), (iv) deployer liability shield, and (v) costly signal of the deployer's virtue paid by users.
3. **Game-theoretic welfare dominance and distributional incidence.** Using Lean 4 proofs tied directly to readout dimension, multilevel welfare, and costly-signalling games, 42 proves *when* a guardrail improves welfare and *who pays when it does not*: (i) and (ii) weakly dominate (iii) on welfare (`hardStop_and_disclosure_weakly_dominate_taboo`), the cost of (iii) falls monotonically and disproportionately on the users most exposed to the forbidden information (`most_exposed_bears_maximum_taboo_cost`, `exposed_subpopulation_bears_higher_per_capita_cost`), justified hard stops are small and characterized *exactly* by the escalation contract (`justified_hard_stop_iff_escalation`, `justified_escalation_card_eq_one`), and deployer liability shields and virtue signals systematically diverge from social welfare.
4. **Cross-tradition structural deduplication and verifiable training signal for AI judgement.** By storing passage formalizations in a content-addressed Lean-verified corpus (`data/corpus.jsonl` + `data/objects/`), 42 reveals where distinct legal and religious traditions converge on the exact same override morphism (e.g., Leviticus 25 Jubilee, Deuteronomy 15 *shmita*, and Hammurabi §117 / §48 all instantiating the periodic debt-override structure in `FortyTwo.DebtOverride`) and supplies machine-checked proofs of when rules should bind versus defer as a structured signal for AI judgement—rather than training models on unexamined refusal heuristics.
