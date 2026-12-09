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

The group identifications (Kariera generates the Klein four-group, Aranda the dihedral group of
order 8) are proved in the kinship census library, `lean/Kinship/Classical.lean`
(`kariera_isKleinFour`, `aranda_same_sectionGroup`), which is not imported here and is not
re-proved; this folder adds the general theorems and the cousin rules.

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
| `mbd_iff_commute` | Matrilateral cross-cousin marriage is permitted for every man iff `c w = w c` | BRIDGE (Weil 1949) |
| `fzd_iff` | Patrilateral cross-cousin marriage is permitted for every man iff `c w⁻¹ c⁻¹ = w` | BRIDGE (White 1963) |
| `bilateral_involution` | If both are permitted, `w² = 1`: restricted exchange | PROVED |
| `parallel_cousins_own_class` | Father's brother's and mother's sister's children are of ego's own class | PROVED |
| `parallel_permitted_iff` | Marriage with them is permitted iff `w` fixes ego's class | PROVED |

## 2. Kariera and Aranda (`Sections.lean`)

| Declaration | Statement | Label |
|---|---|---|
| `kariera_w`, `kariera_c` | Kariera four sections: marriage `0↔1, 2↔3`, patrilineal descent `0↔2, 1↔3` | DEFINITION |
| `kariera_mbd`, `kariera_fzd` | Both first cross-cousins are of the wife's class: bilateral cross-cousin marriage, as Radcliffe-Brown records | PROVED |
| `kariera_parallel_forbidden` | Parallel cousins never are | PROVED |
| `mem_classGroup_words`, `connected_of_base` | Generators lie in `⟨w, c⟩`; reaching every class from one gives one society | PROVED |
| `kariera_connected` | The four sections form one society | PROVED |
| `word` | The class relation named by a word in spouse and parent/child | DEFINITION |
| `kariera_terms`, `kariera_terms_card` | Every composition of parent, child and spouse is one of exactly four class relations `1, w, c, w c` | PROVED-WEAKER |
| `aranda_w`, `aranda_c` | Aranda eight subsections (White's labelling): marriage `0↔1, 2↔3, 4↔6, 5↔7`, descent `i↔i+4` | DEFINITION |
| `aranda_first_cousins_forbidden` | Neither first cross-cousin is of the wife's class | PROVED |
| `aranda_mmbdd` | The mother's mother's brother's daughter's daughter always is, as Spencer and Gillen and Radcliffe-Brown record | PROVED |
| `aranda_connected` | The eight subsections form one society | PROVED |
| `arandaTerms`, `aranda_terms`, `aranda_terms_card` | Every composition is one of exactly eight class relations | PROVED-WEAKER |
| (reading) | Section systems encode marriage rules that persons follow and teach | THESIS |

Divergence (target 4): the count proved is of distinct class relations (4 for Kariera, 8 for
Aranda), the elements of the class group reached by words. Recorded kin-term vocabularies
distinguish more (sex, generation, relative age), so this is not a count of kin terms.

## 3. Restricted and generalised exchange (`Exchange.lean`)

Women of lineage `x` marry men of lineage `w x`.

| Declaration | Statement | Label |
|---|---|---|
| `Links` | Every lineage's women eventually reach every other lineage | DEFINITION |
| `cycle_order` | If `w` links all `k` lineages, `w` has order exactly `k` and every exchange cycle has length `k` | PROVED |
| `no_direct_reciprocity` | Then, for `k ≥ 3`, no lineage gives to the lineage it receives from | PROVED |
| `restricted_reciprocal` | Restricted exchange (`w² = 1`) is directly reciprocal | PROVED |
| `restricted_splits` | For `k ≥ 3` restricted exchange cannot link all lineages | PROVED |
| `generalised_is_ring` | Linking generalised exchange is the kula ring relabelled (`KulaCycle.ring_relabelling`) | PROVED |
| `witness` | Three lineages in a cycle: linked, order 3 | ILLUSTRATION |
| (reading) | Generalised exchange integrates many groups without direct return, as the kula ring does | THESIS |

## Label counts

Counted by table row: PROVED 15 · PROVED-WEAKER 2 · BRIDGE 4 · DEFINITION 7 · ILLUSTRATION 1 ·
THESIS 2
