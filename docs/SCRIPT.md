# Script: mathematical anthropology of an undeciphered script in Lean 4

Lean library: [`lean/Anthro/Script/`](../lean/Anthro/Script/), aggregator
[`lean/Anthro/Script.lean`](../lean/Anthro/Script.lean). Namespaces
`Unification.Anthro.Script.{Unicity, Inventory, Mnemonic}`. Build with
`cd lean && lake build Anthro.Script`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms. The
three modules and the aggregator are also listed in `lean/FortyTwoAudit.lean`. Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

This topic asks what can be said, with proofs, about a script nobody can read. The statements are
about abstract objects: **records** (sign sequences on a support), **readings** (a message a
reader proposes for a record), **keys** (a reader's assignment of meanings to signs),
**groupings** of drawn glyphs into signs, and **readouts** from an utterance to its record. They
say when a record cannot pick out its reading, what readers who disagree about the sign list can
still agree on, and what is lost when a record was a memory aid and its readers are gone.

The case is rongorongo, the script of Rapa Nui (Easter Island). Facts about it appear only in
§4, as cited ILLUSTRATION and THESIS rows, and never inside a theorem statement. Nothing here is,
or claims to be, a decipherment.

Scope: human readers only, kept as individuals. A key, a grouping or a reciter state is what one
person holds. Groups enter only as partition cells (a cell of glyph tokens, a fibre of
utterances), never as agents.

Related work in 42: [`LEGIBILITY.md`](LEGIBILITY.md) (a register sees only the coordinates it
records), [`CODES.md`](CODES.md) §6 (a measure that ignores a coordinate cannot see order in it),
the upstream readout modules `Unification.Alignment.Readout` and `Unification.Signalling.*` in
`nine-fourths`, and `FortyTwo.Bridge.Historiography` (archival records as readouts of a past).

## Status legend

* **PROVED**: the Lean statement is the claim in the row, and the statement is new here.
* **PROVED-WEAKER**: a related exact statement is proved; the row says how it differs from the
  claim as first posed.
* **CONDITIONAL**: proved under named premises listed in the row.
* **NAMED PREMISE**: an assumption the model makes and does not derive.
* **DEFINITION**: our formal model of a concept; not a result.
* **ILLUSTRATION**: a finite worked case or a cited fact about the case; not a general theorem.
* **THESIS**: a claim that the mathematics here does not prove.
* **BRIDGE**: a proved statement that restates or specialises a classical result, cited.

No row in this document is NAMED PREMISE: everything the brief asked to prove is proved,
including the entropy inequality.

---

## 1. When a record cannot pick out its reading (`Unicity.lean`)

Model (DEFINITION): a finite set `Ks` of candidate keys, a finite set `Ps` of admissible messages
and a finite set `Cs` of records. `enc : K → P → C` sends a message to a record under a key, and
every candidate key sends every admissible message into `Cs` (`MapsInto`). A reading of `c` is a
pair `(k, p)` with `enc k p = c`. In the parallel-passage part, messages and records have length
`n`: `P = Fin n → M` (meanings), `C = Fin n → Sg` (signs).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `readings` | Readings of a record: pairs in `Ks ×ˢ Ps` that `enc` sends to it | DEFINITION | — |
| `MapsInto` | Every candidate key sends every admissible message into the record set | DEFINITION | — |
| `KeyInjective` | Each key is injective on admissible messages | DEFINITION | — |
| `mem_readings` | Membership in `readings` unfolded | PROVED (helper) | — |
| `sum_readings` | **Double counting**: `∑_{c ∈ Cs} #readings(c) = |Ks|·|Ps|` | PROVED | — |
| `readings_card_le_keys` | With injective keys, a record has at most `|Ks|` readings, one per key | PROVED | — |
| `readings_card_le_one_of_single_key` | With injective keys and at most one candidate key, no record has two readings: all ambiguity is ignorance of the key | PROVED | — |
| `exists_ambiguous` | **Pigeonhole**: if `|Cs| < |Ks|·|Ps|`, some record has at least two readings | PROVED | — |
| `avgReadings` | Average number of readings per record, in `ℚ` | DEFINITION | — |
| `avgReadings_eq` | The average is `|Ks|·|Ps|/|Cs|` | PROVED | — |
| `exists_readings_ge_avg` | Some record has at least the average: `|Ks|·|Ps| ≤ |Cs|·#readings(c)` | PROVED | — |
| `readings_anchor_subset` | An anchor or crib that cuts the keys to `K' ⊆ Ks` only removes readings | PROVED | — |
| `MapsInto.anchor`, `KeyInjective.anchor` | Both hypotheses pass to the anchored key set, so every bound above holds with `|K'|` in place of `|Ks|` | PROVED | — |
| `total_readings_anchor` | **Improvement factor, totals**: `|Ks|·(total after) = |K'|·(total before)` | PROVED | — |
| `avgReadings_anchor` | **Improvement factor, averages**: the anchored average is the old one times `|K'|/|Ks|` | PROVED | — |
| `exists_ambiguous_anchor` | Ambiguity is still forced while `|Cs| < |K'|·|Ps|` | PROVED | — |
| `AgreeOn`, `SharesSegment` | Two messages carry the same meaning, two records the same sign, at each pair of shared positions `S ⊆ Fin n × Fin n` | DEFINITION | — |
| `keysReading` | Keys that give a record at least one reading | DEFINITION | — |
| `parallelKeys` | **Keys surviving a parallel passage**: one key reads both records, and the two messages agree on the shared positions | DEFINITION | — |
| `parallelKeys_antitone_segment` | **The cut is monotone**: more shared positions, fewer surviving keys | PROVED | — |
| `parallelKeys_mono_keys` | Fewer candidate keys (a tighter anchor), fewer survivors | PROVED | — |
| `parallelKeys_subset_inter` | Survivors read each record on its own | PROVED | — |
| `parallelKeys_empty` | With no shared positions, the survivors are exactly the keys that read both records | PROVED | — |
| `card_keysReading_le` | The keys reading a record are no more than its readings | PROVED | — |
| `card_parallelKeys_le` | Survivors number at most the readings of either record | PROVED | — |
| `substitution_agrees_on_shared` | **Same sign, same meaning**: for a sign-by-sign key (`enc k p = σ k ∘ p`, `σ k` injective) the two messages agree on any shared segment | PROVED | — |
| `parallelKeys_substitution` | For sign-by-sign keys the shared segment adds no cut beyond reading both records with one key | PROVED | — |
| `exists_ambiguous`, `avgReadings_eq` read as the counting core of the **unicity distance**: a key-and-message pair outnumbering records forces spurious readings, and Shannon's unicity distance is the record length at which the expected number of spurious keys, here `|Ks|·|Ps|/|Cs| − 1` per record, falls to about zero | (the two theorems) | BRIDGE | C. E. Shannon (1949), *Communication Theory of Secrecy Systems*, Bell System Technical Journal 28(4), 656–715 [verify] |

Reading of the last two PROVED rows. The cut from a parallel passage has two sources. One is that
a single reader must read both records with one key (the intersection in
`parallelKeys_subset_inter`). The other is the agreement condition. For a key that acts sign by
sign, agreement on shared signs is automatic, so only the first source cuts. The agreement
condition does extra work only for keys whose meaning for a sign depends on its context
(polyvalent signs, signs read differently in different positions).

---

## 2. The sign inventory as a quotient (`Inventory.lean`)

Model (DEFINITION): a corpus is a sequence `w : Fin N → T` of graph-level glyph tokens. A
grouping `g : T → G` puts tokens into cells; the reader holding `g` counts two tokens as one sign
exactly when they share a cell. `h` is coarser than `g` when it factors through `g`. A dispute is
a family of admissible groupings, one per reader, that all refine a common coarsest grouping `g₀`.

The entropy part reuses the upstream `whole` definitions without redefining them:
`Unification.Landauer.ProbDist`, `Unification.Landauer.shannonEntropy` (`∑ Real.negMulLog`),
`Unification.Signalling.SelfOpaque.push`, `push_comp` and `shannonEntropy_push_le`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `Coarser` | `h` is coarser than `g`: `h = m ∘ g` for some `m` | DEFINITION | — |
| `coarser_refl`, `Coarser.trans` | Coarsening is reflexive and transitive | PROVED | — |
| `Coarser.eq_of_eq` | A coarser grouping never separates tokens a finer one merges | PROVED | — |
| `readers_agree` | **Readers agree on the coarsest grouping**: two readers whose groupings refine `g₀` compute the same value of any statistic of the coarse transcription | PROVED | — |
| `coarse_transcription` | Merging a reader's transcription up to `g₀` gives the coarsest transcription | PROVED | — |
| `coarse_count_eq` | A reader's per-sign counts, summed over the signs in a coarse cell, give that cell's count | PROVED | — |
| `types` | Number of distinct sign types a grouping finds in a token set | DEFINITION | — |
| `image_coarsen` | The coarser image is the image of the finer image | PROVED | — |
| `types_coarsen_le` | **Sign types fall under coarsening** | PROVED | — |
| `types_coarsen_lt` | Strictly, when two tokens in different cells are merged | PROVED | — |
| `types_coarsest_le` | Every admissible grouping finds at least as many types as the coarsest | PROVED | — |
| `freq` | Frequency distribution of sign types: the upstream `push` of the uniform distribution on positions along `g ∘ w` | DEFINITION | — |
| `freq_coarsen` | A coarser frequency vector is the deterministic merge (pushforward) of the finer one | PROVED | — |
| `entropy_coarsen_le` | **Entropy does not rise under a deterministic merge of cells** (data processing for deterministic maps); proved, from the upstream `shannonEntropy_push_le` | BRIDGE | T. M. Cover & J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley 2006, §2.8 [verify] |
| `entropy_coarsest` | The coarsest grouping has the least entropy of all admissible groupings, and every reader who merges up to it computes the same value | PROVED | — |

---

## 3. Writing against a memory aid, as a readout (`Mnemonic.lean`)

Model (DEFINITION): utterances `U` (a recitation as performed: words, order, voice, occasion and
what the reciter knows), records `R`, and a readout `r : U → R`. This is 42's frame of a
low-dimensional readout of a high-dimensional whole; the theorems are about maps only. Full
writing means `r` is injective on the utterances in use. A memory aid means it is not, and
recovery needs a reciter state `s : U → S` and a decoder `d : R × S → U` with
`d (r u, s u) = u`.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `FullWriting`, `MemoryAid` | `r` is injective on the utterances in use / is not | DEFINITION | — |
| `memoryAid_iff` | A memory aid is exactly a record shared by two distinct utterances in use | PROVED | — |
| `consistent` | Utterances in use consistent with a record | DEFINITION | — |
| `consistent_eq_fibre` | **Without a reciter, the consistent utterances are exactly the fibre** `Us ∩ r⁻¹{x}` | PROVED | — |
| `RecoversAlone`, `RecoversWith` | A decoder recovers every utterance in use from the record alone / from record and reciter state | DEFINITION | — |
| `decoder_fails` | **Any decoder from records alone fails on some utterance** when a fibre has two elements | PROVED | — |
| `exists_decoder_iff` | A decoder from records alone exists iff the writing is full | PROVED | — |
| `exists_reciter_decoder_iff` | A reciter makes recovery possible iff (record, reciter state) separates the utterances in use | PROVED | — |
| `reciter_separates` | Same record and same reciter state imply the same utterance | PROVED | — |
| `fullWriting_reciter` | Full writing needs no reciter: any reciter state will do | PROVED | — |
| `constant_reciter_useless` | A reciter state that is the same for every utterance (nothing held) recovers only what full writing would | PROVED | — |
| `fibre`, `maxFibre` | Fibre of a record in a finite set of utterances; largest fibre size | DEFINITION | — |
| `mem_fibre` | Membership in `fibre` unfolded | PROVED (helper) | — |
| `sum_card_fibre` | The fibres over the records in use partition the utterances | PROVED | — |
| `maxFibre_le_one_iff` | **Maximal fibre size `≤ 1` iff full writing** (finite `U`) | PROVED | — |
| `card_image_eq_iff` | Full writing iff the records in use are as many as the utterances | PROVED | — |
| `card_fibre_le_card_reciter`, `maxFibre_le_card_reciter` | The reciter must have at least as many states as the largest fibre has utterances | PROVED | — |
| `card_recovered_le` | **Records alone recover at most one utterance per fibre**: at most `|r(Us)|` utterances | PROVED | — |
| `card_failed_ge` | Any decoder from records alone fails on at least `|Us| − |r(Us)|` utterances | PROVED | — |

---

## 4. The case: rongorongo

Rows here are ILLUSTRATION (a cited fact read against a model above) or THESIS (a claim the
mathematics does not prove). None enters a theorem statement. Sources for the corpus facts are
the English Wikipedia articles *Rongorongo* and *Decipherment of rongorongo* and the works they
cite; all are marked [verify].

| Fact or claim | Reads against | Label | Source |
|---|---|---|---|
| The surviving corpus is about two dozen wooden objects carrying about **15,000 legible glyphs**. Small corpora keep `|Cs|` (the records actually available) small relative to `|Ks|·|Ps|`, the regime where `exists_ambiguous` forces several readings | §1 `exists_ambiguous` | ILLUSTRATION | Wikipedia, *Rongorongo* [verify] |
| The **Mamari tablet** (text C) carries a sequence identified as a partial **lunar calendar** (Barthel 1958). The article adds that even this section "cannot actually be read": its structure is recognised, its words are not | §1 anchors: a structural crib cuts keys for the calendar signs (`readings_anchor_subset`) without fixing a reading | ILLUSTRATION | T. S. Barthel (1958), *Grundlagen zur Entzifferung der Osterinselschrift*, Hamburg [verify]; Wikipedia, *Rongorongo* [verify] |
| Tablets **P, Q and H** (Great St Petersburg, Small St Petersburg, Great Santiago) share long **parallel passages** | §1 `parallelKeys`: one reader must read all three with one key; more aligned positions, fewer surviving keys (`parallelKeys_antitone_segment`) | ILLUSTRATION | Wikipedia, *Rongorongo* [verify] |
| Barthel's catalogue numbers about **600 signs**; Pozdniakov's reduction to **52 glyphs** is reported to cover **99.7%** of the corpus | §2: readers who disagree on the inventory still agree on every statistic of the coarsest grouping both accept (`readers_agree`, `coarse_count_eq`), and the coarser list has fewer types and no more entropy (`types_coarsen_le`, `entropy_coarsen_le`) | ILLUSTRATION | Barthel (1958) [verify]; K. Pozdniakov & I. Pozdniakov (2007), "Rapanui writing and the Rapanui language: preliminary results of a statistical analysis", *Forum for Anthropology and Culture* 3, 3–36 [verify] |
| "Statistically… neither a pure logography nor a pure syllabary" | §2: sign-type counts and frequency entropy depend on the grouping; which grouping is right is not settled by these theorems | THESIS | Wikipedia, *Rongorongo* [verify] |
| **Radiocarbon, 2024**: Ferrara, Talamo et al. dated four tablets held in Rome; the wood of one was felled **1493–1509** (cal AD), before the first recorded European contact (1722 [verify]). The reported date is a measurement; the inference that the script itself predates contact is the THESIS. Caveats: a wood date is not a carving date (old wood can be carved later); it is one sample from one tablet; the wood may have been driftwood or stored timber | none: dating is outside the models, and nothing above uses it | THESIS | S. Ferrara, L. Tassoni, B. Kromer, S. Talamo et al. (2024), "The invention of writing on Rapa Nui (Easter Island). New radiocarbon dates on the Rongorongo script", *Scientific Reports* 14, 2794, doi:10.1038/s41598-024-53063-7 [verify] |
| If rongorongo worked, at least in part, as a memory aid, its readout `r` was not injective and recovery needed reciter states held by trained people. The 1862 slave raids and the epidemics that followed took most of the knowledge holders. With them went `s`. What survives is `r`'s image, the tablets, and by `card_recovered_le` and `card_failed_ge` meaning recovered from the record alone is bounded by the fibres. Whether, and how far, the script was a memory aid rather than full writing is an open question, and this row does not settle it. It records a loss suffered by the Rapa Nui people, not a judgement on the script | §3 `decoder_fails`, `card_failed_ge`, `constant_reciter_useless` | THESIS | Wikipedia, *Rongorongo* [verify]; the history of the 1862 raids as summarised there [verify] |

---

## Data

No corpus data is included in this repository. Transcriptions of the corpus in Barthel's encoding
exist (rongorongo.org; R. Sproat's rongorongo concordance [verify]), but their licences have not
been checked, and rongorongo.org refused automated access when we tried. A data step is planned
only after a licence check, and any data added will carry its licence in `data/licences.json` as
the open corpus in this repository does.

## Care

Rongorongo is the heritage of the Rapa Nui people. This work credits Rapa Nui scholarship and
the Rapa Nui knowledge holders, past and present, through whom the script and its context are
known, and the researchers whose catalogues and analyses are cited above. It makes no claim to a
decipherment, and it proposes no reading of any sign. The models are about records in general;
the case rows only say where the general statements touch the published facts.

## Next

* **Entropy and segment repetition, from data**: once a transcription is licensed, compute
  `freq` and `shannonEntropy` under Barthel's grouping and under Pozdniakov's, check
  `entropy_coarsen_le` numerically, and count repeated segments across texts.
* **A unicity estimate with real sizes**: put the actual inventory sizes (about 600 against 52)
  and plausible message spaces into `avgReadings_eq` and `exists_ambiguous` to see how many
  readings a record of each length must admit.
* **The calendar as a crib**: model the Mamari calendar sequence as an anchor `K' ⊆ Ks` and
  measure the improvement factor `|K'|/|Ks|` from `avgReadings_anchor`.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `Unicity` | 21 | 8 |
| `Inventory` | 13 | 3 |
| `Mnemonic` | 16 | 7 |

Counted from the `theorem` and `def` declarations in the source (50 theorems, 18 definitions);
`lean/FortyTwoAudit.lean` applies its own filter for auxiliary names and reports 22 / 12 / 16
theorems. Theorem counts include the two helper lemmas `mem_readings` and `mem_fibre`. On the
tables of §1–3 every theorem row is PROVED except two BRIDGE rows (`entropy_coarsen_le`, and the
unicity-distance row over `exists_ambiguous` and `avgReadings_eq`); definitions carry DEFINITION.
§4 has 4 ILLUSTRATION and 3 THESIS rows. There are no NAMED PREMISE rows.
