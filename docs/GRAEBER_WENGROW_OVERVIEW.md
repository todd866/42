# Mathematical Anthropology in Lean 4: A Plain-English Overview of the Graeber–Wengrow Formalisation

*A non-technical guide to `FortyTwo.GraeberWengrow.*` in [`42`](../README.md). For the full claim-by-claim citation, model-boundary, and status table, see [`docs/GRAEBER_WENGROW.md`](GRAEBER_WENGROW.md).*

---

## Why Formalise Anthropology in a Proof Assistant?

At first glance, translating comparative anthropology and archaeology into a proof assistant (Lean 4) looks like a category mistake. Human societies are not triangles, and no proof can establish what people in Uruk IV or seventeenth-century Wendake actually did.

The goal is narrower and more honest: to separate **(1) exact definitions**, **(2) mathematical consequences that follow once a specific formal model is stated**, and **(3) empirical, historical, or normative theses that pure mathematics cannot prove**. Some books in the corpus lend themselves to crisp algebraic, combinatorial, or game-theoretic models; others (especially *Fragments of an Anarchist Anthropology* and much of *Bullshit Jobs*) are largely qualitative taxonomies, manifestos, or empirical critiques that do not formalise beyond definitions and small illustrations. Both outcomes are recorded plainly.

---

## What Is Defined vs. What Is Proved

### 1. Definitions and Formal Restatements

Several famous concepts from the corpus are captured cleanly as mathematical **definitions** (where the book's point is encoded in the definition itself rather than derived as a theorem):

* **Three moral principles as three record structures (*Debt*, 2011).** Baseline communism is defined as a trivial `Unit` record (no accounts kept), exchange as skew-symmetric `ℤ`-valued balances (`ExchangeLedger`), and hierarchy as a fixed-rank monotone precedent counter (`HierarchyLedger`).
* **Three primordial freedoms (*The Dawn of Everything*, 2021) and three forms of domination (Ch. 10).** Exit, refusal, and re-partition are defined on an uncoupled `SocialBranchSpace` (whose 8 boolean combinations are realised by a finite consistency witness); violence, knowledge, and charisma are recorded as a 3-bit `DominationProfile` definition.
* **Anarchist structural constraints (*Fragments of an Anarchist Anthropology*, 2004) and job taxonomies (*Bullshit Jobs*, 2018).** Multiplicity of non-domination forms, counterpower transitions, unanimity vs. majority voting, compliance-theatre actions, and the five job categories are recorded as definitions and small finite illustrations rather than proved theorems.

### 2. Genuine Theorems (Always Explicit About Our Models)

Where a structural mechanism has non-trivial deductive consequences, Lean machine-checks the proof — and we state explicitly which mathematical model is ours (rather than claiming the book's page wrote down the equation):

* **Right-reducibility to zero and monotone weight cannot share one record algebra (*Debt*).** No operation `(R, op, zero)` with a nonnegative weight (`weight zero = 0`) can simultaneously satisfy universal right-reducibility to zero (`∀ r, ∃ δ, op r δ = zero`) and weight-monotonicity on any positive-weight element.
* **One cut-vs-whole obstruction schema across four models (`Synthesis.CutObstructionInstance`).** Whenever a readout `cut : Whole → Cut` merges two states distinguished by `eval : Whole → Val`, no map `Cut → Val` recovers `eval`. That single theorem instantiates to:
  1. any linear scalar pricing map on `d ≥ 2` obligation dimensions (*Debt*),
  2. finite object-valuation when `|Obj| < |Action × Totality × Context|` with injective action-value (*Value Theory*),
  3. any `k`-category bureaucratic schema on `k < |Ω|` states (*Utopia of Rules*), and
  4. a two-regime witness agreeing on `.aggregation` while differing in institutional `menu` (*Dawn of Everything* / `Historiography`).
* **Seasonal switching excludes absorbing states, and traps persist under finite steps (*The Dawn of Everything*).** On any transition graph, no state in a nontrivial mutually reachable pair can be absorbing, and any one-step closed trap stays closed across all finite transition sequences.
* **Ecology-versus-schismogenesis phase transition (*The Dawn of Everything*).** In our additive trait-utility model `polityUtility` coupling an explicit ecological baseline `a := ecoBaseline e` with schismogenic differentiation from a neighbour holding `a`, ecological dominance (`schismW < ecoW`) yields `codeDist a a = 0` and uniquely selects convergence `b = a`, whereas stronger schismogenic differentiation (`ecoW < schismW`) yields `codeDist a (antithesis a) = n` and uniquely selects exact antithesis `b = antithesis a` despite identical ecology `e`.
* **Stranger-king faction neutrality as an exact `↔` (*On Kings*).** Over `≥ 2` factions, genuine kin partiality (`KinPartial`: favouring one's own faction in *both* dispute orientations) is incompatible with permutation-invariant `FactionNeutral`. In our unified merit-plus-kin-solidarity arbiter `affiliatedArbiter aff`, every affiliation — including kin-partial internal arbiters (`aff = some own`) — satisfies `SwapConsistent` (proving argument-order symmetry is *not* faction-neutrality), the stranger (`aff = none`) performs non-constant merit adjudication achieving all three verdicts, and `FactionNeutral (affiliatedArbiter aff) ↔ aff = none`.
* **Modular composite capacity and forced *Mischwesen* (*The Origins of Monsters*).** In our `k`-slot × `m`-template product model `ModularSign k m`, uniform whole-body forms number `m` while modular signs number `m ^ k` (`m ^ k - m > 0` strictly composite for `k, m ≥ 2`). By pigeonhole, marking more than `m` offices collides on base templates alone, whereas `ModularSign k m` supports an injective marking whenever `|Office| ≤ m ^ k` — and for `m < |Office| ≤ m ^ k`, *every* injective marking must use at least one composite figure.
* **Conditional models with explicit named premises (*Utopia of Rules*, *Debt*, *Bullshit Jobs*).** Under our quadratic modelling-cost functional `interpretiveCost` (`L*(B-m)² + c*m²`), sanction asymmetry (`L_D < L_S`) forces strictly higher optimal interpretive labour onto the more exposed agent (`0` when `L_D = 0`), and compressing subordinate branching widens the gap. Under the named conservation premise `MarketEnforcementShift`, eroding informal coordination without reducing total enforcement demand forces formal bureaucracy to expand (*Iron Law of Liberalism*). Under our two-stage `CoerciveDebtGame` and stipulated 2×2 `GoonArmsRace`, credible negative-sum threats sustain repayment as the unique SPE and adversarial hiring forms a strict Prisoner's Dilemma.

---

## Where the Mathematics Stops

Every theorem in `FortyTwo.GraeberWengrow.*` is verified by Lean 4's kernel using only `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms). What Lean does **not** prove is equally clear: it cannot prove that prehistoric societies practised seasonal switching, that Mesopotamian *Mischwesen* arose in Uruk IV, that stranger-kingdoms were the dominant premodern state form, that 37% of contemporary workers hold pointless jobs, or that societies ought to adopt anarchist praxis. Those belong to archaeology, history, ethnography, and human judgement.
