# Graeber and Wengrow in Lean 4: Mathematical Anthropology

This document maps the formal Lean 4 development in [`lean/FortyTwo/GraeberWengrow/`](../lean/FortyTwo/GraeberWengrow/) to the published works of David Graeber, David Wengrow, and Marshall Sahlins. For a plain-English two-page introduction written for anthropologists without a formal-methods background, see [`docs/GRAEBER_WENGROW_OVERVIEW.md`](GRAEBER_WENGROW_OVERVIEW.md).

---

## Framing: Pure Mathematics of the Space of Possible Social Forms

Each Lean module formalises a **structural pattern** described in the corpus as pure mathematics over the space of possible social arrangements, record logics, readouts, and transition systems.

* **Ethnographic and archaeological cases are cited points in that space, never empirical tests of the mathematics.** Pure mathematics is necessarily underdetermined by empirical data; a theorem establishes what follows from stated structural definitions, and what remains logically independent of them.
* **No proxies, no reduction to counts.** Rather than replacing concepts with numerical proxies, each concept is formalised in its own terms: record algebras (trivial vs. cancelling group vs. monotone precedent), branch-space transition graphs, dual readouts on action wholes, asymmetric modelling equilibria, extender operators outside a code, and modular product-space grammars.
* **Strict epistemic separation.** Every empirical, archaeological, or ethnographic identification linking a real society or historical period to a mathematical structure is explicitly tagged `ClaimStatus.conjecture`. Claims that cannot be checked verbatim against a verified source are marked **`UNVERIFIED`** and excluded from theorems.

---

## CLAIM → DECLARATION Table

Status legend:
* **`PROVED`** — machine-checked Lean 4 theorem depending only on `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero custom axioms.
* **`DEFINITION`** — formal mathematical definition capturing an author's concept in their own terms.
* **`NAMED PREMISE`** — explicit structural hypothesis stated as a Lean structure/premise so the exact condition required for a derived conclusion is visible.
* **`THESIS-not-formalisable-and-why`** — historical, ethnographic, archaeological, or normative thesis that pure mathematics cannot prove (with explanation).

### 1. *Debt: The First 5,000 Years* (Graeber 2011, Melville House) — `FortyTwo.GraeberWengrow.Debt`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Baseline communism keeps no accounts ("from each according to their abilities, to each according to their needs") | Ch. 5, pp. 94–95, 98–99: *"there are three main moral principles on which economic relations can be founded... communism, hierarchy, and exchange"*; *"from each according to their abilities, to each according to their needs"* | `Debt.communismStep`, `Debt.communismFold` | `DEFINITION` |
| Baseline communism cannot represent or distinguish transfer imbalance in its record | Ch. 5, pp. 98–99 | `Debt.communism_record_invariant`, `Debt.communism_all_histories_record_eq`, `Debt.communism_cannot_represent_imbalance` | `PROVED` |
| Exchange keeps balanced accounts that cancel to closure so each party can walk away | Ch. 5, p. 106: *"when gift is met with counter-gift or money changes hands and there is no further debt or obligation—each party is free to walk away"* | `Debt.ExchangeLedger`, `Debt.ExchangeLedger.exchange_closure_exists`, `Debt.ExchangeLedger.exchange_total_closure_exists`, `Debt.ExchangeLedger.exchange_memoryless_at_closure` | `PROVED` |
| Hierarchy works by a logic of precedent; repeated gifts harden into custom and never cancel to equality | Ch. 5, pp. 109–112: *"In practice, hierarchy tends to work by a logic of precedent"*; *"Any gift to a superior, especially if repeated three or four times, may become a precedent and added to the web of custom"* | `Debt.HierarchyLedger`, `Debt.HierarchyLedger.hierarchy_precedent_monotone`, `Debt.HierarchyLedger.hierarchy_custom_ratchet`, `Debt.HierarchyLedger.hierarchy_never_cancels_to_zero`, `Debt.HierarchyLedger.hierarchy_status_invariant` | `PROVED` |
| Exchange cancellation and hierarchical precedent monotonicity are algebraically incompatible on any nontrivial record | Structural synthesis of Ch. 5, pp. 106–112 | `Debt.exchange_and_hierarchy_record_logics_incompatible` | `PROVED` |
| Quantifying an open-ended moral obligation into a scalar debt is a lossy projection that merges distinct obligations | Ch. 1, pp. 13–14: *"a creditor has the means to specify, numerically, exactly how much the debtor owes"* | `Debt.OpenObligation`, `Debt.quantifyDebt`, `Debt.quantification_merges_distinct_obligations` | `PROVED` |
| Enforceable debt rests on a credible negative-sum coercive threat; quantification without coercion fails against opportunistic default | Ch. 1, pp. 13–14, 21: *"The way violence, or the threat of violence, turns human relations into mathematics"* | `Debt.CoerciveDebtGame`, `Debt.CoerciveDebtGame.debt_enforcement_is_negative_sum`, `Debt.CoerciveDebtGame.credible_negative_sum_threat_compels_repayment`, `Debt.CoerciveDebtGame.without_coercion_quantification_unenforceable` | `PROVED` |
| Positive compounding never clears debt; clean-slate cancellation is an external re-partition | Ch. 8 / Mesopotamian *andurarum* context (paired with `FortyTwo.DebtOverride`) | `Debt.compoundStep`, `Debt.compounding_never_clears_positive_debt` | `PROVED` |
| Historical societies shifted between credit eras and bullion-warfare eras across 5,000 years | Chs. 8–11 (historical macro-narrative) | *(none — historical claim)* | `THESIS-not-formalisable-and-why` — contingent empirical history of Eurasia/Mediterranean; mathematics describes the credit vs. coercive-debt structures but cannot prove historical chronology. |

### 2. *The Dawn of Everything* (Graeber & Wengrow 2021, FSG) & *"How to change the course of human history"* (*Eurozine*, 2018) — `FortyTwo.GraeberWengrow.DawnOfEverything`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Three primordial freedoms: to move away, to disobey, to create or transform social relationships | *Dawn*, p. 426: *"the three primordial principles of freedom, those which for most of human history were simply assumed: the freedom to move, the freedom to disobey and the freedom to create or transform social relationships"* | `DawnOfEverything.SocialBranchSpace`, `HasExit`, `HasRefusal`, `HasRepartition`, `HasAllThreeFreedoms` | `DEFINITION` |
| The three primordial freedoms are mutually independent structural properties of a branch space | Structural analysis of p. 426 | `DawnOfEverything.SocialBranchSpace.three_freedoms_mutually_independent` | `PROVED` |
| Seasonal variation is reversible switching between distinct social forms; no state on a nontrivial switching cycle is absorbing | *Eurozine* (2018); *Dawn*, Chs. 3 & 5 | `DawnOfEverything.SeasonalSwitching`, `DawnOfEverything.IsAbsorbing`, `DawnOfEverything.switching_excludes_absorbing` | `PROVED` |
| "Getting stuck" as entry into an absorbing state / closed trap; once a freedom is trapped off, internal dynamics cannot recover it without an external re-partition | *Dawn*, Ch. 12: losing *"that freedom to imagine and enact other forms of social existence"* | `DawnOfEverything.IsTrap`, `DawnOfEverything.absorbing_cannot_reach_other`, `DawnOfEverything.trap_closed_under_reachable`, `DawnOfEverything.freedom_loss_irreversible_without_external_repartition` | `PROVED` |
| A single-season monumental archive underdetermines whether a society was permanently hierarchical or seasonally switching | *Dawn*, Chs. 3 & 5 (bridged to `FortyTwo.Bridge.Historiography`) | `DawnOfEverything.single_season_trace_hides_switching` | `PROVED` |
| Three elementary forms of domination (violence/sovereignty, knowledge/administration, charismatic politics) span an 8-point cube; the modern state is the unique 3-axis confluence | *Dawn*, Ch. 10, pp. 365ff: *"the three elementary forms of domination – control of violence, control of knowledge, and charismatic power – can each crystallize into its own institutional form (sovereignty, administration, and heroic politics)"*; *"The modern state is thus a confluence of three political forms"* | `DawnOfEverything.DominationProfile`, `DawnOfEverything.domination_profiles_card_eq_eight`, `DawnOfEverything.confluence_is_unique_third_order` | `PROVED` |
| Schismogenesis: mutual differentiation between interacting societies strictly increases code distance and yields antithetical codes even under identical ecology | *Dawn*, pp. 56–57, Ch. 5 pp. 164–209: *"Bateson coined the term 'schismogenesis' to describe people's tendency to define themselves against one another"* | `DawnOfEverything.codeDist`, `DawnOfEverything.schismStep`, `DawnOfEverything.schismogenesis_strictly_increases_distance`, `DawnOfEverything.schismogenesis_reaches_antithesis`, `DawnOfEverything.codes_form_from_collision_same_ecology` | `PROVED` |
| Specific prehistoric sites (Göbekli Tepe, Poverty Point, Trypillia mega-sites, Teotihuacan) or Indigenous critiques (Kandiaronk) had particular political arrangements | *Dawn*, Chs. 2, 3, 8, 9 | *(none — archaeological/historical claim)* | `THESIS-not-formalisable-and-why` — archaeological and textual interpretation of specific past societies is empirical, not a deductive theorem; Lean proves only the space of possibilities and archival underdetermination. |

### 3. *Toward an Anthropological Theory of Value* (Graeber 2001, Palgrave) — `FortyTwo.GraeberWengrow.ValueTheory`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Value as the importance of actions realised in real or imagined social totalities, contrasted with static object-valuation as two readouts of one whole | Ch. 3, p. 49: *"What if one did try to create a theory of value starting from the assumption that what is ultimately being evaluated are not things, but actions?"* | `ValueTheory.ValueWhole` (`objectReadout`, `actionVal`) | `DEFINITION` |
| Object-valuation reconstructs action value if and only if action value is invariant across all distinct situated actions producing the same object | Structural analysis of Ch. 3, pp. 49–89 | `ValueTheory.ValueWhole.action_value_factors_through_objects_iff` | `PROVED` |
| Whenever distinct situated actions share an object (or `|Obj| < |ActionWhole|`), static object-valuation cannot determine totality-level action value | Ch. 3, pp. 49–89 | `ValueTheory.ValueWhole.object_readout_cannot_determine_action_value`, `ValueTheory.ValueWhole.finite_object_readout_cannot_determine_action_whole`, `ValueTheory.same_physical_act_differs_across_totalities` | `PROVED` |
| Action-readout strictly refines object-readout when distinct relational histories share a token | Ch. 3, pp. 49–89 | `ValueTheory.action_readout_strictly_refines_object_readout` | `PROVED` |
| Particular historical traditions (Marx, Mauss, Turner, Munn) are best synthesised via a specific ethnographic reading of Iroquois wampum or Malagasy tombs | Chs. 1–7 | *(none — interpretive/ethnographic thesis)* | `THESIS-not-formalisable-and-why` — intellectual history and ethnographic synthesis cannot be settled by formal deduction. |

### 4. *The Utopia of Rules* (Graeber 2015, Melville House) — `FortyTwo.GraeberWengrow.UtopiaOfRules`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Optimal interpretive labour under misread penalty `L`, effort cost `c`, and opponent complexity `B` is uniquely `m* = (L / (L + c)) * B` | Ch. 2, pp. 67, 81 | `UtopiaOfRules.interpretiveCost`, `UtopiaOfRules.optimalInterpretiveEffort`, `UtopiaOfRules.interpretiveCost_unique_minimum` | `PROVED` |
| Those relying on unilateral force (`L = 0`) do zero optimal interpretive labour; structural violence (`L_D < L_S`) forces strictly asymmetric modelling burden onto the subordinate | Ch. 2, pp. 67, 81: *"structural violence creates lopsided structures of the imagination... the powerless... do most of the interpretive labor as well"*; *"...those relying on the fear of force are not obliged to engage in a lot of interpretive labor, and thus, generally speaking, they do not"* | `UtopiaOfRules.zero_sanction_implies_zero_interpretive_labor`, `UtopiaOfRules.interpretive_labor_asymmetry_of_structural_violence` | `PROVED` |
| Competitive geometry of branching: keeping own branching `bDom` high while compressing the subordinate's branching `bSub` down simultaneously widens strategic advantage, reduces the dominant's modelling cost, and keeps the subordinate's interpretive burden high | Connection of Ch. 2 interpretive labour to competitive branching geometry & `FortyTwo.Primitives.FaithfulReadout` | `UtopiaOfRules.BranchingCompetition`, `UtopiaOfRules.BranchingCompetition.competitive_geometry_branching_dominance`, `UtopiaOfRules.bureaucratic_form_compresses_subordinate_branching` | `PROVED` |
| Low-dimensional bureaucratic schemas ("structural stupidity") necessarily create blind spots on richer human situations | Ch. 2 (bridged to `FortyTwo.Primitives`) | `UtopiaOfRules.bureaucratic_schema_blind_spot` | `PROVED` |
| Iron Law of Liberalism: if marketisation erodes informal coordination while total stranger-transaction enforcement demand does not fall, formal bureaucracy must strictly expand | Intro., p. 9: *"any market reform... intended to reduce red tape and promote market forces will have the ultimate effect of increasing the total number of regulations..."* | `UtopiaOfRules.MarketEnforcementShift` (`NAMED PREMISE`), `UtopiaOfRules.iron_law_deregulation_expands_bureaucracy` (`PROVED` conditional on premise) | `NAMED PREMISE` + `PROVED` |
| Modern capitalism since the 1970s slowed poetic/material technologies while expanding financialised bureaucracy | Ch. 3 (*"Of Flying Cars and the Declining Rate of Profit"*) | *(none — economic-history claim)* | `THESIS-not-formalisable-and-why` — empirical claim about twentieth-century technological trajectories and R&D allocation. |

### 5. *Bullshit Jobs: A Theory* (Graeber 2018, Simon & Schuster) — `FortyTwo.GraeberWengrow.BullshitJobs`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Productive role vs. pure signal/feudal-retinue role; a zero-output signal role is privately profitable for the patron whenever political rent exceeds wage, yet destroys real social surplus | Ch. 2, p. 37 (*Final Working Definition*); Ch. 5, p. 188 (*"Managerialism has become the pretext for creating a new covert form of feudalism, where wealth and position are allocated not on economic but political grounds"*) | `BullshitJobs.RoleProfile`, `BullshitJobs.RoleProfile.signal_only_role_privately_rational_socially_wasteful`, `BullshitJobs.RoleProfile.productive_role_positive_social_surplus` | `PROVED` |
| Obligatory pretense equilibrium: when public exposure destroys the signal rent and wage, the worker strictly prefers pretending despite psychological disutility | Ch. 2, p. 37: *"even though, as part of the conditions of employment, the employee feels obliged to pretend that this is not the case"* | `BullshitJobs.RoleProfile.pretense_strictly_dominates_exposure` | `PROVED` |
| Adversarial "goons" form a strict Prisoner's Dilemma: mutual hiring is uniquely dominant yet strictly Pareto-inferior and socially negative-sum | Ch. 2, p. 27 (*"goons"*) | `BullshitJobs.GoonArmsRace`, `BullshitJobs.GoonArmsRace.goon_arms_race_prisoners_dilemma` | `PROVED` |
| "Box tickers" alter a low-dimensional compliance readout while leaving the underlying whole invariant | Ch. 2, p. 27 (*"box tickers"*) | `BullshitJobs.BoxTickerAction`, `BullshitJobs.box_ticker_changes_readout_not_whole` | `PROVED` |
| Five-category structural taxonomy: flunkies, goons, duct tapers, box tickers, taskmasters | Ch. 2, p. 27: *"I will call these: flunkies, goons, duct tapers, box tickers, and taskmasters."* | `BullshitJobs.BullshitRoleType`, `BullshitJobs.bullshit_role_types_card_eq_five`, `BullshitJobs.bullshit_mechanisms_distinct` | `PROVED` |
| Specific empirical prevalence of bullshit jobs (e.g. 37% in UK polling) and subjective worker distress prevalence | Chs. 1, 3–4 | *(none — survey/sociological claim)* | `THESIS-not-formalisable-and-why` — empirical labour-market measurement, not a theorem of social geometry. |

### 6. *On Kings* (Graeber & Sahlins 2017, HAU Books) — `FortyTwo.GraeberWengrow.OnKings`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| The extender pattern: a sovereign exercising transgressive exemption over a nonempty internal code necessarily stands outside the code it enforces | Intro. (*Theses on Kingship*), pp. 2–3, 5, 7–9 | `OnKings.CodeSystem`, `OnKings.CodeSystem.sovereign_extender_outside_code`, `OnKings.CodeSystem.universal_sovereign_outside_nontrivial_code` | `PROVED` |
| Stranger-king neutrality: no kin-partial internal member can be strictly faction-neutral across `≥ 2` competing factions, whereas an external stranger admits universal faction neutrality | Intro., p. 5: *"Stranger-kingdoms are the dominant form of premodern state the world around... The kings who rule them are foreign by ancestry and identity."* | `OnKings.IsSymmetricArbiter`, `OnKings.KinPartial`, `OnKings.internal_kin_arbiter_cannot_be_symmetric`, `OnKings.stranger_king_admits_universal_faction_neutrality` | `PROVED` |
| Divine vs. sacred kingship polarity: transgressive divine exemption and full taboo containment are incompatible; imposing ritual taboos strictly shrinks sovereign branching | Intro., pp. 7–9 (divine transgression vs. sacred containment / *"set apart"*) | `OnKings.KingshipRegime`, `OnKings.KingshipRegime.divine_and_taboo_contained_incompatible`, `OnKings.KingshipRegime.sacred_taboo_reduces_sovereign_branching`, `OnKings.KingshipRegime.containToSacred_is_sacred_and_strictly_bounds_divine` | `PROVED` |
| Stranger-kingdoms were empirically *"the dominant form of premodern state the world around, perhaps the original form"* | Intro., p. 5 | *(none — comparative-historical claim)* | `THESIS-not-formalisable-and-why` — comparative empirical frequency across world history cannot be deduced mathematically. |

### 7. *Fragments of an Anarchist Anthropology* (Graeber 2004, Prickly Paradigm Press) — `FortyTwo.GraeberWengrow.AnarchistAnthropology`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Anarchist anthropology's structural constraints (multiplicity of non-domination worlds, active counterpower, preserved primordial freedoms) form a consistent, nonempty subspace of arrangements | p. 12 (*"another world is possible"*); pp. 24–25 (*"a theory of imaginary counterpower"*) | `AnarchistAnthropology.ArrangementSystem`, `SatisfiesAnarchistConstraints`, `AnarchistAnthropology.anarchist_feasible_subspace_nonempty` | `PROVED` |
| Active counterpower prevents any proto-domination state from becoming an absorbing trap | pp. 24–25 | `AnarchistAnthropology.ArrangementSystem.counterpower_prevents_domination_lockin` | `PROVED` |
| Seizing an absorbing state apparatus (changing the officeholder without changing the apparatus) preserves the trap, contrasting structurally with exodus | pp. 60ff (*"revolutionary 'exodus'"*) | `AnarchistAnthropology.seizing_apparatus_preserves_trap` | `PROVED` |
| Consensus eliminates coercive minority override, whereas strict majority rule on `2k + 1` members (`k ≥ 1`) always admits a profile overriding a nonempty dissenting minority | p. 3 (consensus as measuring and containing inner violence) | `AnarchistAnthropology.consensus_eliminates_minority_override`, `AnarchistAnthropology.majority_overrides_strict_minority` | `PROVED` |
| Political/ethical recommendation that contemporary movements adopt anarchist praxis | Entire essay | *(none — normative/political thesis)* | `THESIS-not-formalisable-and-why` — normative commitment is an evaluative choice outside deductive mathematics; Lean characterises the constrained subspace without endorsing it. |

### 8. *What Makes Civilization?* (Wengrow 2010, OUP) & *The Origins of Monsters* (Wengrow 2014, Princeton UP) — `FortyTwo.GraeberWengrow.WengrowMonsters`

| Claim | Source, Verified Quote & Page | Lean Declaration | Status |
|---|---|---|---|
| Modular part grammar (`k` slots × `m` natural templates) has `m` natural whole-body forms, `m ^ k` total signs, and `m ^ k - m > 0` strictly composite (*Mischwesen*) forms for `k, m ≥ 2` | *Origins of Monsters* (2014), pp. 1–40 (esp. pp. 24–25 on *Mischwesen* and modular anatomical recombination) | `WengrowMonsters.ModularSign`, `naturalForms`, `IsComposite`, `compositeForms`, `natural_forms_card_eq`, `modular_space_card_eq_pow`, `composites_card_eq`, `composites_strictly_exceed_natural` | `PROVED` |
| Wengrow's administrative marking wall: if early urban administration needs `M` clearly distinguishable signs with `m < M ≤ m ^ k`, natural whole-body depictions cannot avoid collisions, whereas modular composite recombination solves it and *necessarily* uses composite figures | *Origins of Monsters* (2014), p. 71: *"Through the medium of sealing practices, miniature depiction remained closely tied to the practice of administration, which required the multiplication of standardized and clearly distinguishable signs for the official marking of commodities and documents."* | `WengrowMonsters.natural_forms_insufficient_for_large_administration`, `WengrowMonsters.composite_recombination_solves_administration_marking` | `PROVED` |
| Mechanical reproduction (cylinder seals, moulds) yields occasion-invariant, cross-site authentication of seal identity | *Origins of Monsters* (2014), p. 71 | `WengrowMonsters.MechanicalSealSystem`, `WengrowMonsters.mechanical_reproduction_standardises_identity` | `PROVED` |
| Modular composite image-making and modular early commodity/token accounting are canonically isomorphic product-space constructions | *What Makes Civilization?* (2010), Chs. 1, 3–4 (pp. 30–90); *Origins of Monsters* (2014) | `WengrowMonsters.ModularAccountRecord`, `WengrowMonsters.composite_imagery_equiv_modular_accounting`, `WengrowMonsters.composite_and_accounting_equal_capacity` | `PROVED` |
| Historical dating and cognitive-epidemiological diffusion of *Mischwesen* across Uruk IV Mesopotamia, Dynastic Egypt, and Bronze Age Eurasia | *Origins of Monsters* (2014), Chs. 2–5; *What Makes Civilization?* (2010) | *(none — archaeological/cognitive-history claim)* | `THESIS-not-formalisable-and-why` — archaeological chronology and cultural transmission pathways are empirical findings. |

### 9. Cross-Work Synthesis & Logical Independence — `FortyTwo.GraeberWengrow.Synthesis`

| Claim | Role in Corpus | Lean Declaration | Status |
|---|---|---|---|
| Unified cuts-vs-whole obstruction across *Debt*, *Value Theory*, *Utopia of Rules*, and *Dawn of Everything* | Shows four distinct critiques are instances of one mathematical obstruction | `Synthesis.unified_social_cuts_do_not_fix_whole` | `PROVED` |
| Exchange and Hierarchy are independently realisable | Accepting one record logic does not imply presence of the other | `Synthesis.exchange_and_hierarchy_independently_realisable` | `PROVED` |
| Hosting a hierarchical phase is independent of being trapped in an absorbing state | Seasonal hierarchy ≠ getting stuck | `Synthesis.hierarchy_phase_independent_of_absorbing_trap` | `PROVED` |
| Sovereignty, administration, and charisma are mutually independent first-order axes | Formalises *"why the state has no single origin"* (*Dawn*, Ch. 10) | `Synthesis.domination_axes_independently_realisable` | `PROVED` |
| Modular composite administration is logically independent of coercive debt | Wengrow's sealing standardisation does not require Graeber's violence-backed debt | `Synthesis.modular_administration_independent_of_coercive_debt` | `PROVED` |
| Freedom profiles × Domination profiles span 64 structurally distinct points | Joint combinatorial map of social possibilities | `Synthesis.freedom_and_domination_joint_space_card` | `PROVED` |
| Embedding into `42`'s cross-domain category `WholeWithReadouts` | Inherits the four-part unification schema shared across `42` | `Synthesis.graeberWengrowSystem`, `Synthesis.graeberWengrow_satisfies_unified_schema` | `PROVED` |

---

## Items Marked `UNVERIFIED` or Left Out of Theorems

To keep every theorem and citation strictly honest:

1. **Exact page numbers for *What Makes Civilization?* (Wengrow 2010)**: only chapter-level and section-range attribution (Chs. 1, 3–4, pp. 30–90) could be verified without direct access to the print edition; verbatim page-pinned quotations from Wengrow (2010) are therefore **`UNVERIFIED`** and omitted from theorems (all verbatim quotes in `WengrowMonsters` are from *The Origins of Monsters*, 2014, p. 71, where the text was verified).
2. **Exact page numbers for *The Origins of Monsters* (Wengrow 2014) cognitive-modularity passages beyond p. 71**: pagination differs between the 2014 hardcover and 2020 paperback editions; only the verified p. 71 quote is cited verbatim, while pp. 24–25 (*Mischwesen* framing) is noted as a conceptual range without verbatim quotation.
3. **Verbatim quotes for Graeber & Sahlins (2017) *On Kings* pp. 7–9**: the conceptual distinction between divine kingship (transgression) and sacred kingship (ritual containment / being *"set apart"*) is verified, while exact multi-sentence page-pinned quotations on pp. 7–9 are marked **`UNVERIFIED`** and omitted from theorems (only the verified p. 2, p. 3, and p. 5 quotations are cited verbatim).
4. **Verbatim quotes for *The Dawn of Everything* (2021) Ch. 12 pagination**: edition pagination differs between UK (Allen Lane) and US (FSG) printings; the verbatim p. 426 quote (FSG) and pp. 56–57 Bateson quotes are verified, while Ch. 10 and Ch. 12 quotes are cited by chapter without claiming a single universal page number across editions.
5. **Non-formalisable empirical/ethnographic details left out**: specific ethnographic narratives (Tiv brass rods, Kwakiutl potlatch rituals, Yurok money-medicine, Wendat councils, Shilluk regicide, Malagasy *famadihana*, Uruk bevel-rimmed bowls, specific YouGov poll numbers) are cited only as external points of reference (`ClaimStatus.conjecture`), never encoded as axioms or proved as mathematical necessities.
