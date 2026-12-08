# Mathematical Anthropology in Lean 4: A Plain-English Overview of the Graeber–Wengrow Formalisation

*A two-page non-technical guide to `FortyTwo.GraeberWengrow.*` in [`42`](../README.md). For the full claim-by-claim citation and theorem index, see [`docs/GRAEBER_WENGROW.md`](GRAEBER_WENGROW.md).*

---

## Why Formalise Anthropology in a Proof Assistant?

At first glance, translating comparative anthropology and archaeology into a mathematical proof assistant (Lean 4) sounds like a category mistake. Human societies are not triangles, and no proof can tell us what people in Uruk IV or seventeenth-century Wendake actually did.

That is precisely the point. **Pure mathematics is always underdetermined by empirical data.** Geometry does not "test" Euclid by measuring coastlines; it maps the space of possible shapes, states what necessarily follows from a given structural assumption, and shows which features can vary independently.

This formalisation treats the combined career of David Graeber and David Wengrow (together with Marshall Sahlins's *On Kings*) in the same spirit: as a **pure mathematics of the space of possible social forms**. Ethnographic and archaeological cases are points located inside that space, never empirical tests of the theorems. Every concept is formalised in the authors' own terms—never reduced to a proxy score, never collapsed into raw counts, and never requiring endorsement of any political programme.

---

## What the Lean Formalisation Actually Adds

Prose arguments in social theory routinely tangle three distinct things: **(1) exact structural definitions**, **(2) logical consequences that follow unavoidably from those definitions**, and **(3) independent empirical claims that happen to be argued in the same chapter**. Putting the corpus into a machine-checked proof assistant forces those three layers apart.

### 1. Exact Statements of Core Structures

* **Three moral principles as three record logics (*Debt*, 2011).** Rather than treating "baseline communism," "exchange," and "hierarchy" as vague cultural moods, the formalisation states them as three distinct record structures: *no ledger at all* (communism), *skew-symmetric additive accounts with exact cancellation* (exchange), and *monotone precedent logs over fixed status ranks* (hierarchy).
* **Three primordial freedoms and "getting stuck" (*The Dawn of Everything*, 2021; *Eurozine*, 2018).** The freedoms to move away, to disobey, and to reorganise social relationships become explicit branch-space properties (exit, refusal, re-partition). Seasonal variation becomes reversible cyclic switching between distinct social forms; "getting stuck" becomes entry into an **absorbing state** or closed trap subset.
* **Action-valuation versus object-valuation (*Toward an Anthropological Theory of Value*, 2001).** Both are formalised as readouts of one underlying whole of situated human actions inside real or imagined social totalities—one sensitive to relational context and totality, the other projecting solely onto static tokens.
* **Interpretive labour and competitive geometry (*The Utopia of Rules*, 2015).** Structural violence is modelled as asymmetric sanction exposure between two agents modelling each other's behaviour, coupled to each agent's effective branching (discretionary options kept open versus rigid scripts imposed on the other).
* **Productive roles versus costly-signal economies (*Bullshit Jobs*, 2018).** Roles are decomposed into real social output versus private political/status rent, distinguishing five exact waste mechanisms (flunkies, goons, duct tapers, box tickers, taskmasters).
* **Stranger-kings and divine vs. sacred kingship (*On Kings*, 2017).** Sovereignty is formalised as an *extender*—an operator standing outside the internal code it enforces—paired with the polarity between transgressive divine exemption and ritual taboo containment.
* **Composite imagery and early administration (*What Makes Civilization?*, 2010; *The Origins of Monsters*, 2014).** Anatomical decomposition and recombination (*Mischwesen*) are formalised as a modular product grammar over `k` slots and `m` natural templates, alongside deterministic mechanical stamping (cylinder seals).

### 2. What Necessarily Follows from What

Once stated cleanly, several famous anthropological insights turn out to be **airtight mathematical theorems**:

* **Exchange and hierarchy cannot share one record algebra.** Exchange requires universal cancellation to zero ("each party is free to walk away"); hierarchy requires a monotone precedent ratchet (repeated gifts harden into custom and never cancel back to equality). Lean proves that no single record operation can satisfy both on any nontrivial precedent.
* **Losing a freedom inside a trap cannot be healed from inside.** On any nontrivial seasonal switching cycle, no social form is absorbing. Conversely, once a society enters a closed trap where a freedom is absent, *no finite sequence of internal transitions* can recover that freedom; recovery requires an external re-partition outside the internal rules. Similarly, changing who sits in the sovereign chair inside an unchanged absorbing apparatus (*Fragments of an Anarchist Anthropology*, 2004) leaves the trap untouched.
* **Four separate critiques are one mathematical obstruction.** Quantified debt merging distinct moral obligations (*Debt*), static commodities erasing distinct social totalities (*Value Theory*), `k`-box bureaucratic forms flattening lived situations (*Utopia of Rules*), and single-season monumental archives failing to separate permanent hierarchy from seasonal switching (*Dawn of Everything*) all instantiate the exact same theorem: *low-dimensional cuts do not fix the high-dimensional whole*.
* **Unilateral force necessarily creates asymmetric interpretive labour.** When one agent is shielded from misread sanctions by force while the other is exposed, the dominant agent's optimal modelling effort drops to literally zero. Pushing the subordinate's behavioural branching down through rigid scripts while keeping one's own discretion high simultaneously widens strategic leverage and slashes the dominant's cognitive burden.
* **Why monsters proliferate alongside early urban administration.** With `m` natural animal templates and `k ≥ 2` modular anatomical slots, natural whole-body depictions top out at `m` distinguishable signs, whereas modular recombination produces `m^k` signs (`m^k - m > 0` strictly composite *Mischwesen*). As soon as an urban administration requires more than `m` clearly distinguishable official marks, natural forms *must* collide by the pigeonhole principle, and any collision-free modular sealing code *must* employ composite figures. Moreover, modular anatomical recombination and modular commodity/token accounting are mathematically the exact same product-space construction.
* **Why kings come from outside.** No member bound by kin solidarity to one of `≥ 2` competing factions can be strictly faction-neutral across all disputes, whereas an external stranger admits strict symmetry; and any sovereign permitted to suspend an internal code cannot itself be bound by that code without contradiction.

### 3. Where the Authors' Claims Are Logically Independent

Equally valuable for scholarly debate are the **independence proofs**—explicit finite models showing where one claim does *not* force another:

1. **The three primordial freedoms are mutually independent.** Exit, refusal, and re-partition occur in all `2³ = 8` combinations; having one does not automatically supply the others.
2. **The three elementary forms of domination are mutually independent.** Control of violence (sovereignty), control of knowledge (administration), and charismatic politics span an 8-point cube, formalising *The Dawn of Everything*'s argument that the state has no single origin and that the modern state is merely one three-axis confluence.
3. **Seasonal hierarchy does not imply getting stuck.** Hosting a hierarchical phase during part of the year is completely consistent with reversible switching and non-absorbing dynamics.
4. **Wengrow's modular administration is logically independent of Graeber's coercive debt.** A society can run a full modular composite sealing and commodity-accounting system alongside zero-accounting baseline communism, with zero violence-backed debt.
5. **Exchange ledgers and hierarchical precedent are independently realisable.** Neither structure logically entails the presence of the other; they coexist as separate layers in the same society.
6. **The Iron Law of Liberalism requires an explicit named premise.** Deregulation expands bureaucracy *provided* marketisation erodes informal communal coordination while total enforcement demand for impersonal transactions does not fall—turning a polemical slogan into a transparent conditional conservation law.

---

## Where the Mathematics Stops

Every theorem in `FortyTwo.GraeberWengrow.*` is mechanically verified by Lean 4's kernel with zero `sorry` placeholders and zero custom axioms. What Lean does **not** prove is equally explicit: it cannot prove that Upper Palaeolithic foragers practised seasonal switching, that Mesopotamian *Mischwesen* first crystallised in Uruk IV, that 37% of contemporary workers hold pointless jobs, or that humanity *ought* to choose egalitarian arrangements. Those belong to archaeology, history, ethnography, and human judgement. What the formalisation offers is a clean, inspectable map of the structural space in which all those arguments move.
