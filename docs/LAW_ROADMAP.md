# Law Roadmap

The legal layer (`lean/FortyTwo/Law/`) of the `42` programme, starting with medicolegal doctrine.
Context: law as the competitive application for local AI; verified reasoning a lawyer or court can check step by
step, not "pass the bar". Prior art (Dec 2026): Catala (Inria; French and US tax), LegalLean (Legal Engine, UK),
LexLean (UOR Foundation), Microsoft civil procedure in Lean (2022), Pramaana Labs (reported $27M, Lean for law
and tax). None has an ontology underneath; Australian medicolegal law looked unclaimed (not yet searched directly).

All authorities below are **to verify against the primary source** before they enter a module's docstring as cited.

## Track 1: medicolegal (Australia, WA first)

| # | Doctrine | Authority to verify | Status |
|---|---|---|---|
| 1 | Duty to warn of material risk; peer practice does not decide it; consent as a code-forming layer graded by mental state | *Rogers v Whitaker* (1992) 175 CLR 479; *Chatterton v Gerson* [1981] QB 432; *Papadimitropoulos v R* (1957) 98 CLR 249 (all to verify) | **proved** (`FortyTwo/Law/Medicolegal/Consent.lean`, `ConsentCode.lean`, 7 Dec) |
| 2 | Causation for failure to warn (would this patient have declined? factual causation + scope of liability) | *Chappel v Hart* (1998); *Wallace v Kam* (2013); Civil Liability Act 2002 (WA) causation provisions (all to verify) | **proved** (`FortyTwo/Law/Medicolegal/Causation.lean`, 7 Dec) |
| 3 | Standard of care for health professionals; peer opinion defence and its limits (incl. whether it covers warnings) | Civil Liability Act 2002 (WA), health-professional standard of care provision (s 5PB — to verify) | next |
| 4 | Capacity and consent; who may consent for an adult without capacity; advance health directives | Guardianship and Administration Act 1990 (WA) (to verify) | planned |
| 5 | Involuntary treatment criteria (all limbs must hold) | Mental Health Act 2014 (WA) (to verify) | planned |
| 6 | Mandatory notifications about practitioners, including WA's treating-practitioner difference | Health Practitioner Regulation National Law (WA) (to verify) | planned |
| 7 | Gillick competence and minors' consent | *Gillick* (UK, 1985); *Marion's case* (1992) 175 CLR 218 (all to verify) | planned |
| 8 | Open disclosure and apology protections | Civil Liability Act 2002 (WA) apology provisions; Australian Open Disclosure Framework (all to verify) | planned |

## Track 2: ontology & 42 bridge

Tie each module to 42 and nine-fourths:
- Forms and statutes as fixed records of a patient-indexed whole (`Consent.universal_form_is_everything`).
- Consent code bridged to 42's guardrail ontology (`GuardrailClass.disclosure`: informed consent = honest
  disclosure + patient choice on an `AppendOnlyLog`, proved in `FortyTwo/Law/GuardrailBridge.lean`).
- The aperture theorem as "what a legal test can resolve about a person".
- The Games library (coordination, costly signalling, holdup insurance) for institutional behaviour.

## Track 3: tooling

Statute text in, Lean statement out, with a local model drafting and Lean checking (the medicine/law local-AI thesis).
Not started; build after track 1 has ~5 doctrines to test against.

## Scope and data policy

Only abstract legal doctrine, statutory structure, and formal proofs belong in this repository. No patient or case data ever enters it.
