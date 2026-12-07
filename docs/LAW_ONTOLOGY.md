# What the law is, ontologically

Core thesis:

> "The law is interesting because it's similar to economics. It's an engine, not a camera. Like, the thing that is
> the law, ontologically, it's a class of games, and there's a right way to play it and there's a wrong way to play
> it. And it's possible for judges and lawyers and stuff to come up with bad laws that aren't reflective of the deep
> concept that is the law. Whereas, you know, a bad law can still be codified and be useful, but it's not the law in
> the ontological sense. And so similarly, it would be useful to have a record of every law and every case report
> ever, but that would not be the same as having a model of what the law is. You know, it's a high-dimensional to
> low-dimensional system. Some layers are colliding in low-dimensional, some layers are high-dimensional. Rules cannot
> define good."

> "Consent is a code forming layer with a big element of mens rea."

## How the project reads this

| Ontology | Law | Physics analogue (nine-fourths) |
|---|---|---|
| The high-dimensional whole | The class of games people play with each other (*the law* in the ontological sense) | The whole |
| Low-dimensional records | Statutes, judgments, forms, case reports (*a* law, codified) | Measurements, records at a cut |
| Code-forming layers | Consent, contract, verdict: low-dimensional codes formed between minds, graded by mental state | Registration, Landauer-priced records |
| A bad law | A cut that misreads the game: codified and possibly useful, but not the law | A record that misrepresents the whole |
| "Engine, not camera" (MacKenzie's phrase for finance models) | Codifying a rule changes how the game is played | The record acts back on the whole |

**Design consequence.** The model is the game class; Lean proves things about it. Statutes and case reports are
*data*: anchors the model is checked against, the way `PHYSICS_CONTACT.md` anchors theorems to measurements. A
complete archive of cases is not a model of the law, as a complete archive of measurements is not physics.

**"Rules cannot define good", as a theorem to prove.** A finite rule set is a low-dimensional record. If goodness
depends on distinctions the record does not keep, two situations exist that the rules treat identically and that
differ in goodness (the blindness proposition of *The Player–Complexity Bound*; `CutsVsWhole` in nine-fourths;
the aperture theorem). Already instanced in
`FortyTwo.Law.Medicolegal.Consent.universal_form_is_everything` and connected to `FortyTwo.Primitives.low_dim_rule_cannot_determine_good`.

**No low-dimensional standard of rightness is needed.** Core principle: "you don't need a standard of
rightness. Like, people who understand the deep concept of what the law is, they know what the right way to play it
is without them necessarily having a low-dimensional model of that. You know, it's a high-dimensional structure."
Demanding a rule that defines right play is the error "rules cannot define good" names. The expert is a
*tracker* of the game class: a mind of enough complexity that it evolves isomorphically with the whole instead of
computing from a rulebook (nine-fourths `Complexity/Tracking.lean`: a faithful tracker needs at least the
whole's state count, `injectiveTracker_card_le`). Polanyi's tacit knowledge and Dworkin's Hercules name the
phenomenon; the ontology says why it works.

**What can still be checked from outside.** Not the rightness of a ruling against a rule, but the complexity of the
judge: their rulings across many cases are play seen through an aperture, and its rank reveals the complexity of
the model they carry (the aperture theorem). A judge whose rulings collapse to a few distinctions is playing a
low-dimensional cut of the law.

**Connection to 42's Guardrail Ontology.** Informed consent in `FortyTwo.Law.Medicolegal.ConsentCode` is the
medicolegal instance of `GuardrailClass.disclosure` (`FortyTwo.Guardrails`): honest disclosure of material risks
and procedure nature plus the patient's recorded choice on an append-only audit log (`AppendOnlyLog`), bridged
formally in `FortyTwo.Law.GuardrailBridge`.

**Lineage to engage, not repeat.** Hart (*The Concept of Law*, positivism, open texture); Fuller (*The Morality of
Law*); Finnis (*Natural Law and Natural Rights*); Dworkin (*Law's Empire*, law as integrity, the right-answer
thesis); Hayek (*Law, Legislation and Liberty*: nomos vs thesis); MacKenzie (*An Engine, Not a Camera*, 2006).
Citations to verify before use.
