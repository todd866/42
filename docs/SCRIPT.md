# Script: mathematical anthropology of an undeciphered script in Lean 4

Lean library: [`lean/Anthro/Script/`](../lean/Anthro/Script/), aggregator
[`lean/Anthro/Script.lean`](../lean/Anthro/Script.lean). Namespaces
`Unification.Anthro.Script.{Unicity, Inventory, Mnemonic, Signatures}`. Build with
`cd lean && lake build Anthro.Script`.

Every module ends with an axiom audit: each declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or custom axioms. The
four modules and the aggregator are also listed in `lean/FortyTwoAudit.lean`. Citations marked
[verify] have not been checked against the source for volume, page or exact wording.

This topic asks what can be said, with proofs, about a script nobody can read. The statements are
about abstract objects: **records** (sign sequences on a support), **readings** (a message a
reader proposes for a record), **keys** (a reader's assignment of meanings to signs),
**groupings** of drawn glyphs into signs, and **readouts** from an utterance to its record. They
say when a record cannot pick out its reading, what readers who disagree about the sign list can
still agree on, and what is lost when a record was a memory aid and its readers are gone. Section
5 turns 42's anthropology categories into **signatures**: patterns in a record that a reader can
look for without knowing the script, with a detector (`tools/script_signatures.py`).

The case is rongorongo, the script of Rapa Nui (Easter Island). Facts about it appear only in
section 4 and in the ILLUSTRATION run in the Data section, never inside a theorem statement.
Nothing here is, or claims to be, a decipherment.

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
| `mamari_nights` | 28 distinct night names written with 2 signs: any decoder from the signs alone gets at least 26 wrong | PROVED (the counting); the inputs are NAMED PREMISES | Corpus count: Ca6–Ca9 has 45 crescents of two types (040 ×28, 041 ×17) in 28 night slots. Night names: about 30 distinct names per month. Sources: Thomson 1891, as dated and checked by Guy 1990 and discussed by Horley; Rjabchikov, arXiv:1405.6092 (Hiro, Ata, Ari, Kokore tahi … Mauri-kero, Mutu); arXiv:2512.17525 (East Polynesian comparison). Guy's lunar-calendar reading of Mamari Ca6–9 is the one generally accepted result (Wikipedia, *Decipherment of rongorongo*). The night-per-crescent slotting is Guy's. |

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

## 5. Signatures: patterns that can be found without the key (`Signatures.lean`)

Model (DEFINITION): a **record** is a list `l : List α` over an unknown sign alphabet `α`. A
**relabelling** is a bijection `σ : Equiv.Perm α`, or an equivalence `e : α ≃ β`, acting by
`List.map`. A **key-free observable** is a predicate or statistic that every relabelling leaves
unchanged. A **key** is `k : α ≃ M` into meanings; the **reading** of `l` is `l.map k`. Nobody
knows which key is right, so any verdict a reader can defend must come out the same under every
key: `keyIndependent_iff_keyFree` says such verdicts are exactly the relabelling-invariant ones.
This is why a calendar can be found in a script nobody reads: "the same sign recurs every `p`
places" does not use the meaning of any sign.

Each template below is a small exact predicate on `List α`. Its invariance is proved for every
equivalence `α ≃ β` (`*_map_iff`), hence it is key-free (`*_keyFree`).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `KeyFree`, `KeyFreeStat` | A predicate / statistic on records that every relabelling leaves unchanged | DEFINITION | — |
| `Equivariant` | A record map that commutes with relabelling | DEFINITION | — |
| `keyFree_const`, `KeyFree.and`, `KeyFree.or`, `KeyFree.not` | **Key-free predicates are closed under `∧`, `∨`, `¬`** | PROVED | — |
| `KeyFree.iInter`, `KeyFree.iUnion` | and under `∀`, `∃` over parameters that are not signs (periods, lengths) | PROVED | — |
| `KeyFreeStat.comp`, `KeyFreeStat.pred` | Any function of a key-free statistic, and any test `F l ∈ S`, is key-free | PROVED | — |
| `KeyFree.comp_equivariant`, `KeyFreeStat.comp_equivariant` | **Composing with a relabelling-equivariant record map keeps key-freeness** | PROVED | — |
| `equivariant_reverse`, `equivariant_take`, `equivariant_drop`, `keyFreeStat_length` | Reversal, prefixes and suffixes are equivariant; length is key-free | PROVED | — |
| `canon` | First-occurrence form: each sign replaced by the position of its first occurrence | DEFINITION | — |
| `idxOf_map_of_injective` | An injective relabelling preserves first-occurrence positions | PROVED (helper) | — |
| `canon_map`, `keyFreeStat_canon` | **The first-occurrence form is key-free**, so every function of it is (the detector computes every score on it) | PROVED | — |
| `KeyIndependent` | A verdict on readings gives the same answer under every two keys | DEFINITION | — |
| `keyFree_of_keyIndependent` | A key-independent verdict is relabelling-invariant on readings | PROVED | — |
| `recordVerdict_keyFree` | **If the reading is `key ∘ record` and the verdict may not depend on the key, the verdict on records is relabelling-invariant** | PROVED | — |
| `keyIndependent_of_keyFree`, `keyIndependent_iff_keyFree` | Conversely; key-independent ⇔ key-free whenever some key exists | PROVED | — |
| `map_iff_of_forward` | A property carried forward along every equivalence is preserved and reflected (helper for the templates) | PROVED (helper) | — |
| `Periodic`, `Cycle`, `Calendar` | (a) Period `p`; a block of length `p > 0` repeated at least once; a cycle with optionally one intercalated cell (`l = u ++ x :: v`, `u ++ v` a cycle) | DEFINITION | — |
| `Periodic.map`, `Cycle.map`, `Calendar.map`, `periodic_map_iff`, `cycle_map_iff`, `calendar_map_iff`, `calendar_keyFree`, `hasCalendar_keyFree` | Invariance and key-freeness of (a) | PROVED | — |
| `Periodic.drop_prefix` | After its first block a periodic record restarts: `l.drop p` is a prefix of `l` | PROVED | — |
| `Chain`, `HasChain` | (b) `n₀ L n₁ L … n_{k-1}` with one linker `L` and distinct names `nᵢ ≠ L`; contains such a chain of at least `k` names | DEFINITION | — |
| `map_intersperse`, `Chain.map`, `chain_map_iff`, `HasChain.map`, `hasChain_map_iff`, `hasChain_keyFree` | Invariance and key-freeness of (b) | PROVED | — |
| `chain_length`, `count_intersperse`, `chain_count_linker`, `count_intersperse_of_ne`, `chain_count_name` | A chain of `k ≥ 1` names has `2k − 1` cells, the linker fills `k − 1`, every name at most one | PROVED | — |
| `chain_linker_freq` | **Linker frequency bound**: with `k ≥ 2` names, `length ≤ 3 · count L` | PROVED | — |
| `chain_linker_most_frequent` | With `k ≥ 3` names the linker is strictly the commonest sign | PROVED | — |
| `Slot`, `SlotFormula` | (c) Two blocks equal except in exactly one position; the record contains two such blocks with a frame of at least `m` cells | DEFINITION | — |
| `Slot.symm`, `Slot.length_eq`, `Slot.ne`, `Slot.map`, `SlotFormula.map`, `slotFormula_map_iff`, `slotFormula_keyFree` | Basic facts, invariance and key-freeness of (c) | PROVED | — |
| `Reciprocal`, `HasReciprocal`, `pairCount`, `Balanced` | (d) Distinct `A`, `B` occurring both as `A·B` and `B·A`; bigram count; `#AB = #BA` | DEFINITION | — |
| `Reciprocal.symm`, `Reciprocal.map`, `hasReciprocal_map_iff`, `hasReciprocal_keyFree`, `pairCount_map`, `balanced_map_iff`, `keyFree_balanced` | Invariance and key-freeness of (d) | PROVED | — |
| `Seasons`, `TwoRegime` | (e) A Boolean pattern splits into `≥ k` constant segments of `≥ m` cells, neighbours different; some two-colouring `c` of the signs makes `l.map c` satisfy a pattern test `Q` | DEFINITION | — |
| `twoRegime_map_iff`, `twoRegime_keyFree`, `seasonal_keyFree` | Invariance and key-freeness of (e), for every pattern test `Q` | PROVED | — |
| `SectionCycle` | (f) The record follows an injective successor map `f` with `f^[p] = id` on the signs used | DEFINITION | — |
| `SectionCycle.map`, `sectionCycle_map_iff`, `sectionCycle_keyFree` | Invariance and key-freeness of (f) | PROVED | — |
| `getElem_add_of_isChain`, `SectionCycle.periodic` | **A section cycle of order `p` is a calendar of period `p`** | PROVED | — |
| `kariera_descent_sectionCycle` | A record of sections following Kariera patrilineal descent `kariera_c` is a section cycle of order 2 | ILLUSTRATION | `Anthro.KinshipAlgebra.Sections` |

### Signatures: the map from 42 categories to templates

| 42 category (docs, module) | Template | Lean predicate | Detector score (`tools/script_signatures.py`) |
|---|---|---|---|
| Cyclic circulation: the Kula necklace is held by each partner once in every `n` steps ([`GIFTS.md`](GIFTS.md), `Anthro.Gifts.Kula.necklace_visits_once`); the seasonal round ([`PLEISTOCENE.md`](PLEISTOCENE.md), `Anthro.Pleistocene.SeasonalSnapshot`). 42 has no calendar module of its own | (a) cycle / calendar, one intercalation allowed | `Calendar p`, `Cycle p`, `Periodic p` | `cycle`: longest stretch with `c[t] = c[t+p]`, maximised over `p ∈ [2, 40]`, allowing one inserted cell; ≥ `p` matched cells means two full blocks |
| Descent and lineage ([`KINSHIP_ALGEBRA.md`](KINSHIP_ALGEBRA.md): descent as a map on classes); inheritance along a line ([`PROPERTY.md`](PROPERTY.md), `Anthro.Property.Inheritance`) | (b) chain / genealogy | `Chain L`, `HasChain k` | `chain`: most names in a stretch `n₀ L n₁ L …` with one linker and distinct names |
| A shared ritual formula as a code ([`RITUAL.md`](RITUAL.md) §4, `Anthro.Ritual.RitualReach`); parallel passages (§1, `Unicity.parallelKeys`) | (c) formula with one slot | `Slot`, `SlotFormula m` | `slot`: number of pairs of length-6 windows at Hamming distance exactly 1 |
| Gift and counter-gift ([`GIFTS.md`](GIFTS.md), `Anthro.Gifts.GiftExchange.equal_returns_close`, `Anthro.Gifts.Kula.two_way_on_each_edge`) | (d) reciprocal pairs | `Reciprocal A B`, `pairCount`, `Balanced A B` | `reciprocal`: `∑_{A≠B} min(#AB, #BA)` |
| Seasonal switching between two social forms ([`GRAEBER_WENGROW.md`](GRAEBER_WENGROW.md) §2, `FortyTwo.GraeberWengrow.DawnOfEverything.SeasonalSwitching`) | (e) two-regime alternation | `TwoRegime (Seasons m k)` | `regime`: `1 − changes/(N−1)` for the best two-colouring found (each colour ≥ 20% of tokens), seeded local search |
| Section and subsection systems ([`KINSHIP_ALGEBRA.md`](KINSHIP_ALGEBRA.md), `Anthro.KinshipAlgebra.Sections`) | (f) section cycle | `SectionCycle p` | `section`: longest stretch with a one-to-one successor relation, minus its distinct signs |

### The detector

`tools/script_signatures.py` (standard library only) reads a sign sequence, one record line per
input line, and scores each template on the first-occurrence form of the record (Lean `canon`),
so every score is key-free by construction (`keyFreeStat_canon`). Two null models:

* **Random relabelling**: a random bijection of the sign alphabet. Every score must be unchanged;
  the tool reports PASS or FAIL per template (the empirical face of `KeyFree`).
* **Frequency-preserving shuffle**: a random permutation of positions (`--scope record`) or of
  positions within each line (`--scope line`, which also keeps each line's own frequencies).
  `p = (1 + #{null ≥ observed})/(1 + B)`.

Both shuffles destroy all sequential structure at once, so a small p-value says "not a bag of
signs", not "this is a calendar". The `regime` search is a heuristic; the same search runs on
every null record, so its p-value is valid for the statistic as computed.

Tests (`python3 tools/test_script_signatures.py`, 19 tests, fixed seed 20261218): a synthetic
text of 1,450 tokens over 40 signs with a planted 30-cell cycle repeated three times with one
intercalated cell, a planted chain of 10 names and a planted slot formula (frame 7, five fillers)
is detected (period 30, 60 matched cells; 10 names; 42 slot pairs; each p = 0.005 against 199
shuffles), a shuffle of the same text is not (p > 0.01 for all three), every score is unchanged
under random relabelling, and a text alternating between two disjoint sign sets is detected by
`regime`.

### Prior art

All entries [verify].

* **Mamari lunar calendar** (text C). Barthel (1958) identified the lunar sequence; J. Guy (1990),
  "The lunar calendar of tablet Mamari", *Journal de la Société des Océanistes* 91(2), 135–149,
  doi:10.3406/jso.1990.2882, worked out its structure (night names, intercalated nights). The
  calendar is a single pass of about thirty nights, not a repeated block. [verify]
* **Gv genealogy**. N. A. Butinov and Y. V. Knorozov (1957), "Preliminary report on the study of
  the written language of Easter Island", *Journal of the Polynesian Society* 66(1), 5–17, read a
  repeated pattern on the verso of the Small Santiago tablet (text G) as a genealogy. [verify]
* **Pozdniakov's statistics**. K. Pozdniakov (1996), "Les bases du déchiffrement de l'écriture de
  l'île de Pâques", *Journal de la Société des Océanistes* 103(2), 289–303,
  doi:10.3406/jso.1996.1995; K. Pozdniakov and I. Pozdniakov (2007) (§4): reduction of Barthel's
  inventory and comparison of glyph and syllable statistics. [verify]
* **Sproat's concordance**. R. Sproat (2003), *Approximate string matches in the rongorongo
  corpus*, <https://richardsproat.com/ror/>: suffix-array search for approximate parallel
  passages over a "reduced" Barthel transcription taken from rongorongo.org; longest match
  reported 125 glyphs, between the Great Santiago (H) and the Small St Petersburg (Q) tablets.
  [verify]
* **arXiv 2610.08861**. H. Zenil and A. Uthamacumaran (2026), "Reconstruction of Geometric and
  Structural Aspects of Undeciphered Messages by Information-theoretic Methods": algorithmic
  information dynamics on Phaistos, khipu, rongorongo, Indus and Voynich. For rongorongo (13
  tablets, 11,666 tokens, the rongopy transcription) it reports traversal regularity and that
  comparative structural prediction is indistinguishable from its matched null. [verify]

---

## 6. First corpus pass (lead session, 18 Dec 2026): ILLUSTRATION only

The corpus was a local, uncommitted copy of Philip Spaelti's XML transcription in Barthel codes (kohaumotu.org/Rongorongo/xml): 25 tablets, 314 lines, about 15,400 sign tokens once ligatures are split. It is derived from Barthel (1958) and Fischer (1997) under fair use, so no corpus data is committed here (see Data). Below are short code excerpts and derived counts, with attribution.

| Result | Label | Note |
|---|---|---|
| The Mamari calendar is reproduced. In Ca6–Ca9 the formula `390 041 (378\|315\|375) 041 670 008 078 711` occurs 8 times, separated by runs of crescent `040`. | ILLUSTRATION | This is the known calendar passage (Guy) and checks the parse. The detector in §5 also ranks it the strongest cycle in the corpus. |
| On the Keiti recto, Er1–Er6, a formula anchored by `300 028 004 430 022 380 203` repeats 9 times. Its variable part is a pair of crescents from {040, 041}, and all four ordered pairs occur. A list linked by 203 or 063 follows. | ILLUSTRATION | **Rediscovery.** Pozdniakov (2011 preprint, "Tablet Keiti and calendar-like structures in Rapanui script") tabulates these "alpha-alpha" sequences. He rejects Wieczorek's calendar reading because he treats crescent orientation as allographic [verify]. |
| Sign substitutions in parallel passages (line pairs from different tablets sharing at least 10 glyphs) give 30 candidate equivalence classes. Most are Barthel's near-variants (045~046, 048~049, 254~256, 280~290), which validates the method. The cross-family candidates are 002~021 (10 swaps, chance about 0.08), 400~600 (8, about 0.05), 056~084 (6, about 0.001), 050~132, 072~117 and 010~052. | ILLUSTRATION | These are candidate readings written two ways, by allography or homophony. The null model ignores copy structure, and Pozdniakov's 52-sign reduction probably overlaps. |
| Crescents 040~041 swap 2 times against 16 aligned identical copies. | ILLUSTRATION | Leans toward Pozdniakov's allograph reading. The numbers are small. |
| Leave-one-tablet-out: classes learned without tablet T predict 39 of T's 420 substitutions. A random pairing null gives 3.6 on average (max 9 in 200 runs). | ILLUSTRATION | The classes transfer across tablets, so they behave like stable scribal equivalences, not copying slips. H, P and Q copy one text, so the test is only partly independent. |
| Repeated-slot templates `X a b X`. Gv6 (the Butinov–Knorozov genealogy line) reads `280 076 200 280 730 076 200 730 517 076 200 517`: 3 hits against a shuffled mean of 0.38, p = 0.004, but chosen post hoc. Corpus-wide, the strongest template is `X 004 064 X` (6 distinct X; best-template null P(>=6) = 0.02). On tablet B it extends to the frame `755 X 004 064 X 043 050 X 004 X`, one variable in 4 slots, for X = 330, 381/384 and 063. | ILLUSTRATION | These are key-free list signatures: a fixed frame where only a repeated filler changes, which is how a recited catalogue is built. The Gv6 result sharpens the genealogy reading without confirming it. Prior art for B is unchecked [verify]. |
| Syllabary test. A Rapa Nui syllable bigram model, built from the example sentences in Kieviet's *A Grammar of Rapa Nui* (Language Science Press 2017, CC BY), drives EM homophonic decipherment (Knight et al. 2006). The positive control, held-out Rapa Nui enciphered at rongorongo's size, is recovered 100% at 77 sign types and 78% at 595. A true Rapa Nui cipher fits the forward language better than a reversed one by 0.06–0.18 bits/token. Rongorongo shows 0.00, though it beats its own shuffle by 0.14. | ILLUSTRATION | This disfavours the simple 'one sign = one Rapa Nui syllable, in reading order' hypothesis. A logographic or mnemonic system, an older language stage or a non-CV spelling remain open. Only 2 control replicates; modern Rapa Nui is Tahitian-influenced. |
| Word-sign test: the same EM with Rapa Nui words (top 300) as the hidden chain. The positive control, a 712-type word cipher of held-out Rapa Nui, is recovered 70% with a forward-over-reversed gap of 0.32 bits/token. Rongorongo shows −0.02. The fitted map only matches frequencies (040→*te*), and the Mamari crescent is not read as a moon word. | ILLUSTRATION | Both simple Rapa Nui readings, one sign per syllable and one sign per word, are disfavoured in reading order. The tablets' sequence structure is real but not Rapa Nui order. That fits the mnemonic model of §3, where decoding needs the reciter, and is the expected signature if the tablets were memory aids. |
| Mixed test: 127 frequent Rapa Nui words get whole-word signs and all other words are spelled in syllables. The positive control is recovered 67% with a forward-over-reversed gap of 0.40 bits/token; rongorongo shows 0.01. | ILLUSTRATION | Syllabic, logographic and mixed Rapa Nui encodings are all disfavoured against matched controls (0.06–0.40 vs −0.02 to +0.01). Untested: Old Rapa Nui, which has no corpus; non-sequential reading; a script that skips function words. |
| Independent corroboration of the syllabary test. Korovina, "A Computational Evaluation of Syllabic Hypotheses for Rongorongo: Evidence from N-gram Analysis" (LT4HALA 2026, pp. 177–183), uses a genetic-algorithm substitution search with Rapa Nui n-gram fitness and a noise threshold calibrated on control texts. The CEIPP transliteration scores "well below the noise threshold", and the paper concludes "a pure syllabic model is insufficient". | BRIDGE | A different method on a different transliteration agrees with the syllabic result here. Read from the abstract only [verify body]. |
| In the one passage whose meaning is known, the Mamari calendar (Ca6–Ca9), the 28 night slots are written with only two signs (040 ×28, 041 ×17), while the ethnographic record names each night separately. Here the record is observed to be non-injective, which is the memory-aid property, and `mamari_nights` bounds what the signs alone can recover. | ILLUSTRATION, with a PROVED bound | This tests, rather than assumes, the premise behind the negative results above. The only understood text is a prompt that needs the reciter's list. Depends on Guy's reading (generally accepted) and the documented night lists. |
| Hierarchy test, prompted by the reciprocal deficit: is sign order a rank order? Pair asymmetry within 3 signs is 0.237 against a shuffled maximum of 0.176 (p < 0.01). But the best single ranking of 92 signs fits only 51.6% of precedence (shuffles 51.4%, p = 0.08), and held out per tablet an order learned elsewhere agrees 48–51%. | ILLUSTRATION | Pairs have a strongly preferred order, but no global hierarchy exists. The order is local and formulaic, like a liturgy with fixed phrases, not ranked. This accounts for the reciprocal deficit. |
| People as tokens (Graeber, *Debt*: in human economies, people are the first thing reckoned). Families come from Barthel's hundreds digit: 0–1 objects, 2–5 figures, 6 birds, 7 fish. Figures are 22.8% of signs but 32.0% of the changing slots in repeated 5-sign formulas (shuffled maximum 28.3%), while objects make up 70.9% of the fixed frames. Without the H/P/Q parallel text: figures 26.2% against a null of 22.6% (p ≈ 0.10); birds 9.8% against a base of 6.2% (p ≈ 0.05). Figures carry no more attachments than objects (24.7% vs 25.0%). | ILLUSTRATION | Weak support for figures as the changing, person-like entries and objects as the frame. The bird excess fits the annual birdman (*tangata manu*) succession, but that is speculation. The family boundaries need checking against Barthel 1958 [verify]. |
| People-as-tokens battery. Without H/P/Q, against within-line shuffles: frames whose slot takes 3 or more different figures are 3.0× chance (z = +10), objects 1.6×, birds and fish at chance. Figure, object, figure triples are enriched (z = +7.9) and runs of three figures avoided (z = −2.6). The best linker between figures is **076** (59 against 26.5, z = +7.4; Santiago staff 46 against 21), which Butinov and Knorozov read as a patronymic; the test found it unprompted. But A-076-B, B-076-C chains are at chance (2 against 1.8), the left and right sets are not role-split, and X 076 X is 5× chance. | ILLUSTRATION | Lists of figures separated by linking objects, with 076 the main linker: the shape of a register of persons. It does not show parent-child chaining. Polynesian names recurring across generations could explain X 076 X, but that is speculation. |
| Corpus-wide alternating "genealogy" chains and runs of three or more show no excess over line-shuffles. | ILLUSTRATION | Null result. |

## 7. A human-economy register? (Graeber, *Debt*): the case, tested

**Thesis (THESIS).** Some rongorongo texts may store the information of a human economy in
Graeber's sense (*Debt*, 2011, ch. 6). That information is registers of persons and of the
relations that place them: unions, persons given and taken, persons killed. The tablets would
then be ledgers kept as memory aids by the literate ruling families and priests, read aloud by a
reciter (§3). They would not be written language. This section states what such a register
predicts, proves which predictions a non-reader can check (`Anthro.Script.HumanEconomy`), and
reports the corpus tests. It argues *might be*. It does not argue *is*.

### Ethnography

| Statement | Label | Source |
|---|---|---|
| Islanders named tablet types by content. *Kōhau ika*, "lines of fishes", were lists of persons killed in war, with *ika* "fish" also meaning "war casualty". *Kōhau raŋa* were lists of war refugees. *Kōhau taꞌu* were annals. | NAMED PREMISE | Wikipedia, *Rongorongo*, § Etymology, after Englert [verify Englert 1993] |
| Some tablets supposedly recorded "how many men [a chief] had killed, how many chickens he had stolen" | NAMED PREMISE | Routledge 1919: 251, via Wikipedia note [verify] |
| Many human skulls are inscribed with the single fish glyph 700, read as *ika* "war casualty" | NAMED PREMISE | Wikipedia, *Rongorongo* (uncited there) [verify] |
| Literacy was a privilege of the ruling families and priests. Tablets were valued possessions with proper names | NAMED PREMISE | Wikipedia, *Rongorongo* [verify] |

In a human economy a killing opens a blood debt that only a life can close
(`closing_needs_persons`). A list of the war dead is then a ledger of open person debts. A list
of unions is a ledger of persons given and received.

### Declarations

| Declaration | Statement | Label |
|---|---|---|
| `Transfer`, `personBalance`, `personCount` | Transfers of persons or goods between parties; the balance counts persons | DEFINITION |
| `personBalance_goods`, `abs_balance_le_persons` | Goods leave the person balance unchanged; a list moves it by at most its number of person transfers | PROVED |
| `closing_needs_persons` | Closing a person debt of size `b` takes at least `|b|` person transfers, whatever goods change hands | PROVED |
| `register`, `leftOf`, `rightOf`, `RoleSplit`, `Clean` | A register written `a r b`; the signs before and after `r`; no sign on both sides | DEFINITION |
| `leftOf_register`, `rightOf_register` | In a clean register, the signs before `r` are the first parties and those after it the second | PROVED |
| `register_roleSplit` | A register between two disjoint classes has a role split around its relation sign | PROVED |
| `leftOf_map`, `rightOf_map`, `roleSplit_map_iff`, `roleSplit_keyFree` | The role split survives every relabelling: a non-reader can test for it | PROVED |

### Predictions and corpus tests

All p-values are against within-line shuffles, from the lead session's analysis of the
Barthel-coded corpus (§6; corpus not committed). Results without the H/P/Q parallel text are
given where stated.

| # | A human-economy register predicts | Rival reading it separates from | Result | Label |
|---|---|---|---|---|
| 1 | Persons are the changing entries of fixed frames | liturgy, calendar | Frames whose slot takes 3 or more different **figures** are 3.0× chance (z = +10, no H/P/Q). Objects 1.6×, birds and fish at chance | ILLUSTRATION: **pass** |
| 2 | Persons are separated by relation signs | prose | Figure, object, figure is enriched (z = +7.9) and figure, figure, figure avoided (z = −2.6) | ILLUSTRATION: **pass** |
| 3 | One relation sign dominates between persons | prose | **076** links figures 2.2× chance (z = +7.4) and marks 26 lists of 3 or more different entries (z = +8.6). It was found unprompted; it is Butinov and Knorozov's patronymic and Fischer's phallus | ILLUSTRATION: **pass** |
| 4 | The relation joins two disjoint classes (`register_roleSplit`) | a list of names alone | On the Santiago staff 076 is the strongest role-splitting sign: left/right overlap 0.450 against 0.709, z = −15.7, the next sign at −8.8. Figures and birds stand before it, objects and the 53x figures after | ILLUSTRATION: **pass** |
| 5 | Relations run one way and are not exchanged back | exchange ledger (balanced gift and counter-gift) | Reversed pairs are rarer than chance (§5 reciprocal, p = 1.0 in the excess direction); 0 reversed 076 figure pairs | ILLUSTRATION: **pass** |
| 6 | No single overall ranking of persons | hierarchy ledger (Graeber's precedent logic) | Strong pairwise order (z > 8) but no global rank: 51.6% against 51.4%, held out 48–51% | ILLUSTRATION: **pass**. Separates debt and exchange from rank |
| 7 | Registers are not prose of the language | written Rapa Nui | Syllabic, word-sign and mixed EM tests are all disfavoured against positive controls (§6) | ILLUSTRATION: consistent |
| 8 | Genealogy chains (an issue later appears as a partner) | genealogy | At chance: 2 against 1.8; issue Z later as X, 3 against 2.0 | ILLUSTRATION: **fail** for pure genealogy |
| 9 | The *ika* sign marks persons (700 attached to entries) | — | 700 forms no lists and follows figures less than chance (52 against 63) | ILLUSTRATION: **fail** in this form |
| 10 | Tallies of persons | — | Identical figures repeat back to back above chance (z = +2.7) while objects avoid it (z = −9.6) | ILLUSTRATION: partial |
| 11 | The only text understood elsewhere needs a reciter | full writing | Mamari: 28 named nights written with 2 signs (`mamari_nights`) | PROVED bound on NAMED PREMISES |

**Reading (THESIS).** Seven predictions pass and two fail, with one partial and one proved
bound. The pattern of passes is specific: it separates a person register from liturgy, prose,
the exchange ledger and the hierarchy ledger. The two failures limit the claim. The register is
not a pure genealogy, and the fish sign does not act as a person marker in this transliteration.
What the tests support: **the tablets carry a record structure of exactly the kind a
human-economy register leaves**. That is a fixed frame with changing person entries, joined by a
one-way relation sign between two classes, without global rank. Islanders described the content
of some tablets as lists of persons killed, lists of refugees and tallies of men killed. So
rongorongo *might be* information storage for a human economy. Which persons, which relation,
and whether 076 means union, killing or giving cannot be settled from the record (§3).

## Data

**No corpus data is included in this repository.** Checked 18 December 2026:

| Source | What it is | Stated terms | Decision |
|---|---|---|---|
| C.E.I.P.P. numerical transliteration (rongorongo.org, discontinued; copy of the site as of 2005-02-27 at <http://www.kohaumotu.org/rongorongo_org/>, per-object pages `translit/a.html` … `z.html`, Mamari at `translit/mamari.html`) | Barthel's numerical transliteration as cross-checked and corrected by the Commission Rongorongo of the C.E.I.P.P., one line per tablet line, 25 objects | `copy.html`: "There are no restrictions on copying and distributing the contents of this site as long as the sources are acknowledged and the distribution is non-profit. … Drawings and transliteration of the corpus: C.E.I.P.P." | A stated permission, but non-commercial only. That is not an open licence, and this repository's data policy (`README.md`, `data/licences.json`: "Public-domain and openly licensed sources only") does not admit it. **Not included.** Used once, outside the repository, for the ILLUSTRATION run below (non-profit use with acknowledgement, as permitted) |
| C.E.I.P.P. concordance (`rongorongo_org/concord/`, `concord1.zip`, `concord2.zip`) | KWIC concordance of the same transliteration | as above | Not downloaded |
| kohaumotu.org (P. Spaelti): corpus pages, XML tablet files, parallel-text alignments | Barthel and Fischer transcriptions, with tracings | `Rongorongo/copyright.html`: material drawn from Barthel (1958) and Fischer (1997), "as far as I know under copyright", reproduced "under the assumption that this constitutes fair use"; attribution asked; commercial use needs the copyright holders' permission. No licence | Not included. Plain `curl` returned HTTP 200 for the HTML pages we requested; we did not try the XML files and did not work around any block |
| `jgregoriods/rongopy` (J. G. de Souza, GitHub) | `ga_lstm/tablets/*.csv`, `tablets*.json`: per-line transcription in the C.E.I.P.P. Barthel format; a Barthel→Horley (2021) re-encoding map | Repository licence GPL-3.0; no provenance or licence statement for the transcription itself, which matches the C.E.I.P.P. format | Not included: the GPL covers de Souza's work; it does not show that the transcription was relicensed by its holder |
| arXiv 2610.08861 (Zenil and Uthamacumaran 2026) | Uses the rongopy transcription (its ref. [6]): 13 tablets, 11,666 tokens | "Data and code availability": "The historical source corpora are available from the repositories cited in Methods … Repository links to the historical corpora identify the input sources; they do not constitute a deposit of the analysis code." No new deposit, no new licence | Points back to rongopy |
| R. Sproat (2003), approximate-match concordance (<https://richardsproat.com/ror/>) | Match listings over a reduced Barthel transcription "retrieved from the excellent rongorongo website" | No licence stated; the corpus itself is not distributed | Not a corpus source |
| M. Harris (2010), MRes thesis, Birkbeck [verify]; Harris and Melka (2011a, b), *Journal of Quantitative Linguistics* 18 [verify] | Corpus-linguistic analyses | No public data deposit found | Not a corpus source |

**What access would be needed** to include a corpus: a written grant from the C.E.I.P.P. (the
holder of Barthel's bequest and of the corrected transliteration) placing the transliteration
under an open licence (CC BY, or CC0), or an owner decision that a non-profit, attribution-only
permission is acceptable for `data/script/` as a recorded exception to the data policy. A licence
from P. Horley for the Horley (2021) encoding would be needed for that encoding.

### ILLUSTRATION: the detector on the C.E.I.P.P. transliteration (not in the repository)

Input, fetched 18 December 2026 to a scratch directory outside the repository: the 26
`translit/*.html` pages above, 269 tablet lines. Reduction, after Sproat (2003): every Barthel
compound is split at `-`, `.`, `:` and `'`, letter suffixes and `!`/`?` marks are dropped,
leading zeros removed, and `0` (illegible) dropped. Result: 14,082 tokens, 632 sign types.
Barthel's line order. Run: `python3 tools/script_signatures.py ALL.txt --label --nulls 199`
(`--scope record`, and again with `--scope line`), seed 42, plus each object with more than 200
tokens (A, B, C, D, E, G, H, I, K, N, P, Q, R, S) on its own with `--scope line`. Every score
passed the relabelling check (5 random keys).
Sources acknowledged as asked: transliteration by the Commission Rongorongo, C.E.I.P.P.

Whole corpus (199 shuffles, smallest possible p = 0.005):

| Template | Score | Null max, record / line | p, record / line | Where | Reading |
|---|---|---|---|---|---|
| cycle | 21 matched cells (best period 25, one intercalation) | 5 / 9 | 0.005 / 0.005 | **Mamari, Ca07–Ca08**: `390 41 378 41 670 8 78 711` followed by runs of `40` of varying length, recurring every 12–13 cells | The most regular repetition in the whole corpus lies in the Mamari passage published as a lunar calendar (Barthel 1958; Guy 1990) [verify]. The detector had no key and was not told where to look. This rediscovers a known result; it is not a new one |
| slot | 1,158 window pairs at Hamming distance 1 | 3 / 134 | 0.005 / 0.005 | many objects | Repetition with one varying position is everywhere, as the parallel passages and formulae already documented by Barthel, Pozdniakov and Sproat lead one to expect |
| section | 8 cells beyond the first pass | 4 / 9 | 0.005 / 0.010 | Er07: `92 50 6 670` three times | A short exact repetition; no claim beyond that |
| chain | 7 names, linker `3` | 6 / 9 | 0.005 / 0.075 | Ab03: `8 3 600 3 40 3 50 3 441 3 670 3 99` | Not robust: gone under the within-line null |
| regime | 0.6997 | 0.6938 / 0.7017 | 0.005 / 0.050 | — | Weak; consistent with tablets and lines having their own vocabularies |
| reciprocal | 2,580 | — (null median 2,885 / 2,922) | 1.000 / 1.000 | — | **Null result, in the other direction**: fewer reversed pairs than in shuffles. Ordered sign pairs are rarely followed by their reverse; no gift-exchange signature |

Per object (`--scope line`, 199 shuffles each; 14 objects × 6 templates = 84 tests, so about one
p ≤ 0.01 is expected by chance alone). Detected at p ≤ 0.01:

* **cycle** in A, B, C, E, G, H, P, S (p = 0.005) and Q (0.010). In C (Mamari) it is the
  calendar passage above. Not in D, I, K, N, R.
* **chain** in A (7 names, linker `3`), B (6 names, linker `330`, p = 0.010), and H, P and Q (6
  names, linker `3`, lines Hr03 / Pr03 / Qr03, `42 3 50 3 93 3 27 3 86 3 60`): the last is one
  passage of the known H–P–Q parallel text, so one observation, not three. **Not** in G: the
  strict one-linker template finds no chain on the Small Santiago tablet (best 4 names,
  p = 0.84). The most chain-like stretch of G verso in this transliteration, and our candidate
  for the passage Butinov and Knorozov read as a genealogy (which lines they meant: [verify]), is
  Gv06 `76 200 280 730 76 200 730 517 76 200 517 222`: a two-sign linker and overlapping pairs
  `(a, b), (b, c), (c, d)`, each name written twice. Distinct names, the template's condition,
  exclude it. Not in I (Santiago staff; best 5 names with linker `76`,
  p = 0.76), K or N.
* **slot** in every object tested except R (p = 1.0) and I (p = 0.03).
* **section** in A, B, E, H, P, Q, S (H, P, Q: the same `62 6 1` ×3 in the parallel text).
* **regime** in C, Q, S (0.005), E and K (0.010); borderline in G (0.015) and P (0.045); not in
  A, B, D, H, I, N, R.
* **reciprocal**: an excess in A, B, H, P, Q, S (0.005) and E (0.010), a deficit in G, I and K
  (p = 1.0). Mixed, and probably driven by repeated passages; not read as a signature.

What this does and does not show. Every p-value is against a frequency-preserving shuffle, which
destroys all order at once; small p-values say the record is not a bag of signs. The one result
that matches a template's intended reading is the cycle on Mamari, and it was already known.
Nothing here proposes a reading of any sign.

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
* **A pair-chain template**: `L a₀ a₁ L a₁ a₂ L a₂ a₃ …` (each name written twice, a linker of
  one or more signs), the shape of Gv06 above, with its invariance and a linker-frequency bound
  as for `Chain`; then rerun on G.
* **Stronger nulls**: a shuffle that keeps bigram counts (a first-order Markov null), so that a
  small p-value means more than "not a bag of signs"; and a correction for the 84 per-object
  tests.
* **Licensed data**: ask the C.E.I.P.P. for an open licence for the transliteration (Data), then
  commit it under `data/script/` with a `SOURCE.md` and rerun the ILLUSTRATION from the
  repository.

---

## Counts

| Module | Theorems | Definitions |
|---|---|---|
| `Unicity` | 21 | 8 |
| `Inventory` | 13 | 3 |
| `Mnemonic` | 17 | 7 |
| `Signatures` | 67 | 19 |
| `HumanEconomy` | 14 | 10 |

Counted from the `theorem` and `def` declarations in the source (132 theorems, 47 definitions);
`lean/FortyTwoAudit.lean` applies its own filter for auxiliary names and reports 22 / 12 / 16 / 70
theorems. Theorem counts include the two helper lemmas `mem_readings` and `mem_fibre`. On the
tables of §1–3 every theorem row is PROVED except two BRIDGE rows (`entropy_coarsen_le`, and the
unicity-distance row over `exists_ambiguous` and `avgReadings_eq`); definitions carry DEFINITION.
§4 has 4 ILLUSTRATION and 3 THESIS rows. On the table of §5 every theorem row is PROVED (two
marked helper) except one ILLUSTRATION row (`kariera_descent_sectionCycle`). §7's declaration table is PROVED or DEFINITION throughout. Its ethnography rows are NAMED
PREMISE, and its corpus rows are ILLUSTRATION, with one THESIS reading.
