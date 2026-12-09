# Kinship algebra: marriage classes as permutation groups

Lean: `lean/Anthro/KinshipAlgebra/` (aggregator `Anthro.KinshipAlgebra`). Marriage-class
systems as pairs of permutations on classes. Persons marry and have children; classes and
lineages are labels, not agents. The Australian systems are described only through the class
rules recorded in the cited ethnography and formal literature; readings beyond those rules are
THESIS.

Sources:

- A. Weil (1949), "Sur l'étude algébrique de certains types de lois de mariage (Système
  Murngin)", appendix to C. Lévi-Strauss, *Les Structures élémentaires de la parenté*, Paris:
  Presses Universitaires de France, pp. 278–285.
- C. Lévi-Strauss (1949), *Les Structures élémentaires de la parenté*, Paris: Presses
  Universitaires de France.
- H. C. White (1963), *An Anatomy of Kinship*, Englewood Cliffs: Prentice-Hall, chs. 2–3.
- P. Courrège (1965), "Un modèle mathématique des structures élémentaires de parenté",
  *L'Homme* 5(3–4):248–290 [verify].
- A. R. Radcliffe-Brown (1913), "Three tribes of Western Australia", *Journal of the Royal
  Anthropological Institute* 43:143–194, doi 10.2307/2843166; (1931), *The Social Organization of Australian Tribes*,
  Oceania Monographs 1.
- B. Spencer and F. J. Gillen (1899), *The Native Tribes of Central Australia*, London: Macmillan.

## 1. Weil's classes (`Weil.lean`)

A man of class `x` marries a woman of class `w x`; his children are of class `c x`; siblings
share a class.

| Declaration | Statement | Label |
|---|---|---|
| `Step`, `Related`, `classGroup` | One marriage or birth step between classes; its equivalence closure; the group `⟨w, c⟩` | DEFINITION |
| `related_of_mem`, `related_iff_mem_orbit` | Two classes are linked by marriages and births iff an element of `⟨w, c⟩` carries one to the other | BRIDGE (White 1963) |
| `connected_iff_transitive` | The society is not split into separate sub-societies iff `⟨w, c⟩` acts transitively | BRIDGE (Weil 1949; White 1963) |
| `mother`, `childOfWoman` | Mother's class `w (c⁻¹ x)`; a woman's children's class `c (w⁻¹ y)` | DEFINITION |
| `mbd_class`, `fzd_class` | The mother's brother's daughter is of class `c (w (c⁻¹ x))`, the father's sister's daughter of class `c (w⁻¹ (c⁻¹ x))` | DEFINITION |
| `mbd_iff_commute` | Matrilateral cross-cousin marriage is permitted for every man iff `c w = w c` | BRIDGE (White 1963) |
| `weilF`, `weilG` | Weil's son and daughter maps on marriage types: `f = c`, `g = w⁻¹ c` | DEFINITION |
| `weil_mbd_iff` | In Weil's variables: matrilateral cross-cousin marriage for every type iff `f g = g f` | BRIDGE (Weil 1949) |
| `weil_form_iff` | Weil's `f g = g f` is equivalent to `c w = w c` | PROVED |
| `fzd_iff` | Patrilateral cross-cousin marriage is permitted for every man iff `c w⁻¹ c⁻¹ = w` | BRIDGE (White 1963) |
| `bilateral_involution` | If both are permitted, `w² = 1`: restricted exchange | PROVED |
| `parallel_cousins_own_class` | Father's brother's and mother's sister's children are of ego's own class (unfolds `mother`, `childOfWoman`) | DEFINITION |
| `parallel_permitted_iff` | Marriage with them is permitted iff `w` fixes ego's class (one rewrite by the previous row) | DEFINITION |

## 2. Kariera and Aranda (`Sections.lean`)

| Declaration | Statement | Label |
|---|---|---|
| (premise) | The tables below encode the recorded Kariera and Aranda rules (labelling after White 1963 [verify]) | NAMED PREMISE |
| `kariera_w`, `kariera_c` | Kariera four sections: marriage `0↔1, 2↔3`, patrilineal descent `0↔2, 1↔3` | DEFINITION |
| `kariera_mbd`, `kariera_fzd` | Both first cross-cousins are of the wife's class: bilateral cross-cousin marriage, as Radcliffe-Brown records [verify] | CONDITIONAL |
| `kariera_parallel_forbidden` | A parallel cousin (ego's own class) is never of the wife's class: `w x ≠ childOfWoman w c (mother w c x)` for every `x` | CONDITIONAL |
| `mem_classGroup_words` | `1`, `w`, `c` lie in `⟨w, c⟩` (`one_mem`, `subset_closure`) | DEFINITION |
| `connected_of_base` | Reaching every class from one class by group elements gives one society | PROVED |
| `kariera_connected` | The four sections form one society | PROVED |
| `word` | The class relation named by a word in spouse and parent/child | DEFINITION |
| `kariera_terms`, `kariera_terms_card`, `kariera_words_onto` | Compositions of parent, child and spouse give exactly four class relations `1, w, c, w c`: every word lands among them and each is named by a word | PROVED-WEAKER |
| `kariera_group_iff` | `⟨w, c⟩` is exactly `{1, w, c, w c}` | PROVED |
| `kariera_klein` | Each of `1, w, c, w c` squares to `1` and they commute. With `kariera_group_iff` and `kariera_terms_card`: a group of order 4 and exponent 2. No isomorphism with the Klein four-group is stated | PROVED-WEAKER (cf. Courrège 1965; White 1963) |
| `aranda_w`, `aranda_c` | Aranda eight subsections (White's labelling): marriage `0↔1, 2↔3, 4↔6, 5↔7`, descent `i↔i+4` | DEFINITION |
| `aranda_first_cousins_forbidden` | Neither first cross-cousin is of the wife's class | CONDITIONAL |
| `aranda_parallel_forbidden` | A parallel cousin is never of the wife's class: `w x ≠ childOfWoman w c (mother w c x)` for every `x` | CONDITIONAL |
| `aranda_mmbdd` | The mother's mother's brother's daughter's daughter always is, as Spencer and Gillen and Radcliffe-Brown record [verify] | CONDITIONAL |
| `aranda_connected` | The eight subsections form one society | PROVED |
| `arandaTerms`, `aranda_terms`, `aranda_terms_card`, `aranda_words_onto` | Compositions give exactly eight class relations, each named by a word | PROVED-WEAKER |
| `aranda_group_iff` | `⟨w, c⟩` is exactly those eight | PROVED |
| `aranda_dihedral` | `w`, `c` involutions, `(w c)⁴ = 1`, `(w c)² ≠ 1`, `w c ≠ c w`. With `aranda_group_iff` and `aranda_terms_card`: a group of order 8 generated by two involutions whose product has order 4. No isomorphism with the dihedral group of order 8 is stated | PROVED-WEAKER (cf. Courrège 1965; White 1963) |
| (reading) | Section systems encode marriage rules that persons follow and teach | THESIS |

Divergence: the count proved is of distinct class relations (4 for Kariera, 8 for
Aranda), the elements of the class group reached by words. Recorded kin-term vocabularies
distinguish more (sex, generation, relative age), so this is not a count of kin terms.

## 3. Restricted and generalised exchange (`Exchange.lean`)

Women of lineage `x` marry men of lineage `w x` (the inverse direction of `w` in `Weil.lean`;
nothing below depends on the direction). The set acted on is taken to be the lineages, so "the
order of `w` on lineages" holds by that choice; the reduction from classes to lineages is not
proved.

| Declaration | Statement | Label |
|---|---|---|
| `Links` | Every lineage's women eventually reach every other lineage | DEFINITION |
| `cycle_order` | If `w` links all `k` lineages, `w` has order exactly `k` and every exchange cycle has length `k` | PROVED |
| `no_direct_reciprocity` | Then, for `k ≥ 3`, no lineage gives to the lineage it receives from | PROVED |
| `restricted_reciprocal` | Restricted exchange (`w² = 1`) is directly reciprocal | PROVED |
| `restricted_splits` | For `k ≥ 3` restricted exchange cannot link all lineages | PROVED |
| `generalised_is_ring` | Linking generalised exchange is the kula ring relabelled (`KulaCycle.ring_relabelling` applied to `w`) | PROVED |
| `witness` | Three lineages in a cycle: linked, order 3 | ILLUSTRATION |
| (reading) | Generalised exchange integrates many groups without direct return, as the kula ring does | THESIS |

## Where this runs counter to the program's ontology

What the source gets right: marriage rules in many societies do constrain who may marry
whom by a small number of recorded categories, and writing the rules as permutations makes
exact, checkable statements about cousin marriage, connectedness and exchange cycles. Weil's
and White's algebra is correct for the rules as stated, and the cousin results here are
theorems about those rules.

Where it runs counter. (i) A rule on classes is a low-dimensional proxy for marriage, which
in practice involves persons choosing among many considerations (kin ties, residence,
alliance, age, circumstances) that a class label does not encode; the rule is a coarse
record of that, and conformity to it is not assumed here. (ii) The model is a fixed rule
applied in discrete steps (one marriage, one birth); real marriage networks unfold
continuously and the rules themselves change over time, which the permutation cannot express.
(iii) Each class is a single label with the pair `(w, c)` given in advance; variation
between individuals and exceptions are not modelled. (iv) Exchange is represented as pairwise
links between lineages, a flat picture of what is a web of obligations among many persons;
the reduction from classes to lineages is not proved. (v) The tables are the recorded rules
under a named premise, not a derivation from how the systems arose.

None of this makes the theorems false. It limits what they say about real marriage practice.

## Label counts

Counted by table row: PROVED 12 · PROVED-WEAKER 4 · BRIDGE 5 · CONDITIONAL 5 · NAMED PREMISE 1 ·
DEFINITION 11 · ILLUSTRATION 1 · THESIS 2
