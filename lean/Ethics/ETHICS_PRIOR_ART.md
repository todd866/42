# Formal Ethics Prior Art, Provenance, and the `42` Bridge

## 1. Purpose and Licensing Discipline

This document records the scholarly prior art, software-licensing boundary, and
novel contribution of the Lean 4 formal ethics library under
`Unification/Ethics/` (aggregated by `Unification/Ethics.lean`).

A strict two-track licensing rule governed every file in this directory:

1. **Unlicensed repositories were never downloaded, read, translated, or
   paraphrased.**
   * `github.com/cbenzmueller/LogiKEy` carries **no open-source licence**
     (all rights reserved). None of its Isabelle `.thy` source files were
     downloaded, inspected, or translated.
   * `github.com/racoci/metaethics` (Lean 4 / Isabelle, 2026) carries **no
     open-source licence** (all rights reserved). Only its public repository
     metadata (description, language, dates, licence status) was checked to
     document it as a neighbouring effort; none of its source files were
     downloaded or consulted.
2. **Permissively licensed AFP entries vs. clean-room formalisation from
   published papers.**
   * The Isabelle Archive of Formal Proofs (AFP) entries by Christoph
     Benzmüller and collaborators (listed in §2) are released under the
     **BSD-3-Clause License** (`https://www.isa-afp.org/LICENSE`). One AFP
     entry (`GewirthPGCProof`) was ported closely to Lean 4
     (`Unification/Ethics/GewirthPGC.lean`), preserving the full BSD-3-Clause
     copyright notice and disclaimer in the file header and in
     `Unification/Ethics/NOTICE`.
   * Every other module (`SemanticalEmbedding.lean`, `DyadicDeontic.lean`,
     `InputOutput.lean`, `GodelOntological.lean`, `FortyTwoBridge.lean`) was
     formalised **clean-room in Lean 4** directly from the published
     mathematical definitions and theorems in peer-reviewed papers and
     handbooks.

---

## 2. Prior Art Survey

### 2.1 The LogiKEy Methodology and Published Papers

Christoph Benzmüller, Xavier Parent, Leendert van der Torre, Ali Farjami,
David Fuenmayor, and collaborators developed the **LogiKEy** methodology
(Benzmüller, Parent & van der Torre 2020, *Artificial Intelligence* **287**,
103348): using **shallow semantical embeddings (SSE)** inside classical
higher-order logic (HOL, specifically Isabelle/HOL) to represent non-classical
normative, modal, and deontic logics as polymorphic definitions over a type of
possible worlds, enabling interactive and automated reasoning over ethical and
legal theories.

Key published works in this lineage (all citations verified via Crossref /
OpenAlex / AFP):

* **Shallow semantical embedding in HOL:**
  * C. Benzmüller and L. C. Paulson (2010), *Multimodal and intuitionistic
    logics in simple type theory*, Logic Journal of the IGPL **18**(6),
    881–892, doi `10.1093/jigpal/jzp080`.
  * C. Benzmüller and L. C. Paulson (2013), *Quantified Multimodal Logics in
    Simple Type Theory*, Logica Universalis **7**, 7–20,
    doi `10.1007/s11787-012-0052-y`.
* **LogiKEy framework and normative reasoning:**
  * C. Benzmüller, X. Parent, and L. van der Torre (2018), *A Deontic Logic
    Reasoning Infrastructure*, LNCS 10936, pp. 65–76,
    doi `10.1007/978-3-319-94418-0_6`.
  * C. Benzmüller, X. Parent, and L. van der Torre (2020), *Designing
    normative theories for ethical and legal reasoning: LogiKEy framework,
    methodology, and tool support*, Artificial Intelligence **287**, 103348,
    doi `10.1016/j.artint.2020.103348`.
  * C. Benzmüller, D. Fuenmayor, and B. Lomfeld (2024), *Modelling
    Value-Oriented Legal Reasoning in LogiKEy*, Logics **2**(1), 31–78,
    doi `10.3390/logics2010003`.
* **Dyadic deontic logic (Åqvist E and Carmo–Jones DDL):**
  * G. H. von Wright (1951), *Deontic Logic*, Mind **60**(237), 1–15,
    doi `10.1093/mind/lx.237.1`.
  * A. Ross (1944), *Imperatives and Logic*, Philosophy of Science **11**(1),
    30–46, doi `10.1086/286823` (original *Theoria* **7**, 53–71, 1941).
  * R. M. Chisholm (1963), *Contrary-to-Duty Imperatives and Deontic Logic*,
    Analysis **24**(2), 33–36, doi `10.1093/analys/24.2.33`.
  * L. Åqvist (1984 / 2002), *Deontic Logic*, in *Handbook of Philosophical
    Logic* (1st ed., pp. 605–714, doi `10.1007/978-94-009-6259-0_11`; 2nd ed.,
    vol. 8, pp. 147–264, doi `10.1007/978-94-010-0387-2_3`).
  * J. Carmo and A. J. I. Jones (1997 / 2002), *A New Approach to
    Contrary-to-Duty Obligations*, Defeasible Deontic Logic, pp. 317–344,
    doi `10.1007/978-94-015-8851-5_13`; and *Deontic Logic and
    Contrary-to-Duties*, in *Handbook of Philosophical Logic* (2nd ed.,
    vol. 8, pp. 265–343, doi `10.1007/978-94-010-0387-2_4`).
  * C. Benzmüller, A. Farjami, and X. Parent (2018 / 2022), *Åqvist's Dyadic
    Deontic Logic E in HOL*, EasyChair Preprints, doi `10.29007/t29j`; and
    *Dyadic Deontic Logic in HOL: Faithful Embedding and Meta-Theoretical
    Experiments*, Logic, Argumentation & Reasoning, pp. 353–377,
    doi `10.1007/978-3-030-70084-3_14`.
* **Input/Output logic:**
  * D. Makinson and L. van der Torre (2000), *Input/Output Logics*, Journal of
    Philosophical Logic **29**(4), 383–408, doi `10.1023/a:1004748624537`.
  * D. Makinson and L. van der Torre (2001), *Constraints for Input/Output
    Logics*, Journal of Philosophical Logic **30**(2), 155–185,
    doi `10.1023/a:1017599526096`.
  * M. Olszewski, X. Parent, and L. van der Torre (2024), *Permissive and
    regulative norms in deontic logic*, Journal of Logic and Computation
    **34**(4), 728–763, doi `10.1093/logcom/exad024`.
* **Gewirth's Principle of Generic Consistency (PGC):**
  * A. Gewirth (1978), *Reason and Morality*, University of Chicago Press.
  * D. Fuenmayor and C. Benzmüller (2018), *Formalisation and Evaluation of
    Alan Gewirth's Proof for the Principle of Generic Consistency in
    Isabelle/HOL*, Archive of Formal Proofs,
    `https://www.isa-afp.org/entries/GewirthPGCProof.html`.
  * D. Fuenmayor and C. Benzmüller (2019), *Mechanised Assessment of Complex
    Natural-Language Arguments Using Expressive Logic Combinations*, LNCS
    11715, pp. 112–128, doi `10.1007/978-3-030-29007-8_7`; and *Harnessing
    Higher-Order (Meta-)Logic to Represent and Reason with Complex Ethical
    Theories*, LNCS 11672, pp. 412–418, doi `10.1007/978-3-030-29908-8_34`.
* **Gödel's ontological argument and modal collapse:**
  * C. A. Anderson (1990), *Some Emendations of Gödel's Ontological Proof*,
    Faith and Philosophy **7**(3), 291–303, doi `10.5840/faithphil19907325`
    (discussing Scott's 1972 variant and Sobel's 1987 modal-collapse result).
  * C. Benzmüller and B. Woltzenlogel Paleo (2014), *Automating Gödel's
    Ontological Proof of God's Existence with Higher-order Automated Theorem
    Provers*, ECAI 2014, Frontiers in Artificial Intelligence and Applications
    **263**, 93–98, doi `10.3233/978-1-61499-419-0-93`.
  * C. Benzmüller, L. Weber, and B. Woltzenlogel Paleo (2017),
    *Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy*,
    Logica Universalis **11**, 139–151, doi `10.1007/s11787-017-0160-9`.
  * A. Kanckos and B. Woltzenlogel Paleo (2017), *Variants of Gödel's
    Ontological Proof in a Natural Deduction Calculus*, Studia Logica **105**,
    553–586, doi `10.1007/s11225-016-9700-1`.

### 2.2 Isabelle Archive of Formal Proofs (AFP) Entries by Benzmüller et al.

Every Benzmüller formal-ethics / modal-logic entry indexed on `isa-afp.org`
was checked for licence status:

| AFP Entry | Authors | Licence | Status in `Unification/Ethics/` |
| :--- | :--- | :--- | :--- |
| `GewirthPGCProof` | D. Fuenmayor, C. Benzmüller | BSD-3-Clause | **Ported closely** (`GewirthPGC.lean`, BSD notice preserved in header & `NOTICE`) |
| `CondNormReasHOL` | X. Parent, C. Benzmüller | BSD-3-Clause | Not ported directly; `DyadicDeontic.lean` built clean-room from published Åqvist / Carmo–Jones papers |
| `GoedelGod` | C. Benzmüller, B. Woltzenlogel Paleo | BSD-3-Clause | Not ported directly; `GodelOntological.lean` built clean-room from ECAI 2014 / Scott–Sobel papers |
| `Notes_On_Goedels_Ontological_Argument` | C. Benzmüller, D. Scott | BSD-3-Clause | Reference only (clean-room in `GodelOntological.lean`) |
| `SimplifiedOntologicalArgument` | C. Benzmüller | BSD-3-Clause | Reference only |
| `Types_Tableaus_and_Goedels_God` | D. Fuenmayor, C. Benzmüller | BSD-3-Clause | Reference only |
| `FaithfulPMLinHOL` | C. Benzmüller | BSD-3-Clause | Reference only (clean-room SSE in `SemanticalEmbedding.lean`) |
| `Lowe_Ontological_Argument` | D. Fuenmayor, C. Benzmüller | BSD-3-Clause | Reference only |

### 2.3 Contemporary Lean 4 Neighbour: `racoci/metaethics` (2026)

* **Repository:** `https://github.com/racoci/metaethics` (created 2026-09-01,
  Lean 4 and Isabelle/HOL; **unlicensed** / all rights reserved).
* **Scope (from public repository description):** Implements a "Unitary
  Normative Core (UNC)" metatheory of normativity in Isabelle/HOL (LogiKEy)
  and Lean 4, proving deontic equivalence, metaethical bridge constraints, and
  normative bisimulation invariance to compare competing metaethical positions.
* **Boundary:** Cited strictly as a contemporary neighbouring effort in Lean 4
  formal ethics. Because the repository has no open-source licence, none of
  its files were downloaded, inspected, or copied; our implementation is
  entirely independent and focuses on bridging classic deontic / I/O / PGC /
  ontological formalisations to finite-readout obstruction theorems and
  contrary-to-duty override layers in `42`.

---

## 3. Module-by-Module Provenance Table

| Lean Module | Provenance | Core Contents |
| :--- | :--- | :--- |
| `Unification/Ethics/SemanticalEmbedding.lean` | **Clean-room** (published papers) | Kripke modal SSE (`WProp`, `kBox`, `kDia`), frame correspondences (`D`, `T`, `4`, `B`, `5`), Standard Deontic Logic (`KD`), Ross's paradox, both horns of Chisholm's CTD paradox (`chisholm_sdl_inconsistent`, `chisholm_sdl_alt_nonindependent`). |
| `Unification/Ethics/DyadicDeontic.lean` | **Clean-room** (published papers) | Åqvist's System `E`/`G` (preference-based dyadic deontic logic) and Carmo–Jones `DDL` (conditions 5a–5d, `O⟨φ\|σ⟩`, `O_a`, `O_i`); failure of antecedent strengthening and factual detachment; explicit 4-world finite models proving consistency and non-triviality of Chisholm's CTD set in both systems (`chisholm_aqvistE_consistent`, `chisholm_cjddl_consistent`). |
| `Unification/Ethics/InputOutput.lean` | **Clean-room** (published papers) | Makinson–van der Torre `out₁`–`out₄`, inclusion diamond (`out₁ ⊆ out₂, out₃ ⊆ out₄`), `SI`/`WO`/`AND` for all four, `OR` for `out₂`/`out₄`, `CT` for `out₃`/`out₄`, failure of Identity (`out4_no_identity`), and explicit finite countermodels separating `out₂` and `out₃` (`out2_strictly_stronger_than_out3_OR`, `out3_strictly_stronger_than_out2_CT`). |
| `Unification/Ethics/GewirthPGC.lean` | **BSD-3-Clause port** (AFP `GewirthPGCProof`) | Faithful Lean 4 port of `CJDDLplus.thy`, `ExtendedDDL.thy`, and `GewirthArgument.thy`: Kaplanian contexts, indexical validity, `boxD`, `PGC_weak`, `PGC_strong`, `recognizeOtherPPA`, exemplary inferences; upgraded to zero global axioms (`GewirthModel`), explicit kernel-checked 2-world consistency proof (`gewirthTwoWorldModel`), and premise-audit diagnostic (`pgc_unconditional_from_goodness3`). |
| `Unification/Ethics/GodelOntological.lean` | **Clean-room** (published papers) | Scott's variant of Gödel's ontological argument in constant-domain `S5` (`ScottGodelModel`): `T1`, `C`, `T2`, `T3`, monotheism (`godlike_unique`), Sobel's modal collapse (`modal_collapse`, `modal_collapse_box_iff`, `modal_collapse_dia_iff`), and consistency model (`trivialScottGodelModel`). |
| `Unification/Ethics/FortyTwoBridge.lean` | **Original (`42`)** | Connects deontic logic to `Unification.Anthro.PoliticalEconomy.RulesAndGood`: `DeonticCode`, `finite_deontic_code_cannot_determine_good`, `boolean_norm_tuple_cannot_determine_good`, `override_free_deontic_code_bounds_behaviour`, `CTDOverride`, `ctd_primary_and_override_coherent`, and `ctd_override_beats_rigid_code_welfare`. |

---

## 4. What `42` Adds Beyond LogiKEy and the AFP Entries

1. **Zero-axiom structure packaging and kernel-checked consistency models.**
   In Isabelle/HOL LogiKEy and AFP developments, domain premises are typically
   introduced via global `axiomatization` blocks and checked for consistency
   via bounded model-finding (`nitpick`). Here, every frame condition,
   deontic condition, ontological axiom, and conceptual explication is an
   explicit field of a Lean 4 structure (`SDLFrame`, `AqvistEModel`,
   `CJDDLModel`, `GewirthModel`, `ScottGodelModel`), so the entire library
   adds **zero custom axioms** (depending only on `[propext, Classical.choice,
   Quot.sound]`) and every consistency claim is proved by constructing an
   explicit finite Lean model.
2. **Constructive premise-audit findings.**
   * In `GewirthPGC.lean`, porting `GewirthArgument.thy` with explicit proof
     terms surfaces a sharp premise-minimality finding
     (`pgc_unconditional_from_goodness3`): because `explicationGoodness3`
     asserts `◇_p φ → O⟨φ | □^D(Good a φ)⟩` and `sem_5ab` forces the condition
     of any obligation to be satisfiable, instantiating `φ = FWB a` with
     `explicationFWB2` already yields `⌊Good a (FWB a)⌋^D` and therefore
     `rightTo a fwb` unconditionally, without invoking `actsOnPurpose`,
     `essentialPPA`, `explicationGoodness1`, `explicationGoodness2`, or
     `explicationFWB1`.
   * In `DyadicDeontic.lean`, formalising Carmo & Jones's original 2002
     quantified `O⟨B | A⟩` over conditions 5(a)–5(d) separates it cleanly from
     the `5e`-augmented variant used in `CJDDLplus`: under `5a`–`5d`, a
     ranked 4-world Chisholm model satisfies `O_i a` and `O_a (¬t)` while
     refuting both `O_a t` and `O_i (¬a)`.
3. **Finite deontic codes as low-dimensional readouts over worlds
   (`FortyTwoBridge.lean`).**
   Formal deontic logic typically studies internal consistency and inference
   rules of a fixed normative code. `42` embeds deontic codes into the
   readout/partition geometry of `Unification.Anthro.PoliticalEconomy.RulesAndGood`:
   * Any finite deontic code `C : DeonticCode W k` (including any `m`-rule
     binary norm profile with `2^m < |W|`) necessarily merges distinct worlds
     and cannot factor an injective goodness function `good : W → β`
     (`finite_deontic_code_cannot_determine_good`,
     `boolean_norm_tuple_cannot_determine_good`).
   * Enforcing a rigid `k`-state deontic code without override restricts
     distinguishable behaviours and horizon-`n` futures to at most `k`
     (`override_free_deontic_code_bounds_behaviour`).
4. **Contrary-to-duty obligations as the formal override structure.**
   In `42`, a low-dimensional rule cannot exhaust the high-dimensional good,
   so a viable normative architecture requires a structured **override layer**
   governing action once the primary rule fails or is broken. `CTDOverride`
   formalises contrary-to-duty obligations directly as that override layer,
   showing both that it induces a conflict-free Åqvist preference hierarchy
   (`ctd_primary_and_override_coherent`) and that shifting from a rigid
   override-free code (`a = 0`) to an interior override-capable operating point
   strictly lifts multilevel welfare from non-positive to strictly positive
   (`ctd_override_beats_rigid_code_welfare`).
