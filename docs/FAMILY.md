# Family: conflict and allocation in Lean 4

Classical models of conflict and allocation within human families, in
[`lean/Anthro/Family/`](../lean/Anthro/Family/) (aggregator `Anthro.Family`). Each is a
stated model with its assumptions listed. The rows labelled **BRIDGE** are textbook theorems
stated faithfully and proved; the rows labelled PROVED are this library's own lemmas and
corollaries around them. Interpretations of human behaviour are **THESIS** and are kept
out of theorem statements. Kinship terminology systems are not covered here.

All theorems depend only on `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
`native_decide` or custom axioms. Citations marked [verify] have not been checked against the
source for volume, page or exact wording.

Status legend as in [`LIFE_HISTORY.md`](LIFE_HISTORY.md). Each row carries one label:
**PROVED**, **PROVED-WEAKER**, **CONDITIONAL**, **DEFINITION**, **ILLUSTRATION**,
**NAMED PREMISE**, **THESIS**, **BRIDGE**.

---

## 1. Parent–offspring conflict — `Anthro.Family.ParentOffspring`

Model (DEFINITION): investment `x > 0` in the current offspring brings benefit `B x` to it
and cost `C x` to the parent's future offspring, both in offspring-fitness units. Someone
related by `r` to those future offspring values `x` by `B x − r C x`. The parent is equally
related to all its children, so its valuation is the case `r = 1`. The current offspring has
`r = r_sib`: `1/2` if its future siblings are full siblings, `1/4` if they are half siblings.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `valuation`, `IsOptimum` | `B x − r C x`; maximiser over positive investments | DEFINITION | Trivers 1974, Am. Zool. 14, 249–264 [verify] |
| `first_order` | At an interior optimum, `B' = r C'`; for the parent, `B' = C'` | BRIDGE | Trivers 1974 [verify]; Godfray 1995, Nature 376, 133–138 [verify] |
| `optimum_decreasing_in_relatedness` | `B` concave, `C` convex, `0 ≤ r < r'`, `C' > 0` at the `r'` optimum: the `r` optimum is strictly larger | PROVED | — |
| `offspring_prefers_more` | `B` concave and `C` convex on `(0, ∞)`, both optima exist, `B` and `C` differentiable at the parent's optimum `x_p`, and `C'(x_p) > 0`: the offspring (`0 ≤ r < 1`) has its optimum strictly above `x_p` | BRIDGE | Trivers 1974 [verify] |
| `half_sibs_want_more` | `B` concave and `C` convex on `(0, ∞)`, both optima exist, `B` and `C` differentiable at the full-sibling optimum (`r = 1/2`), and `C' > 0` there: the half-sibling optimum (`r = 1/4`) is strictly larger | PROVED | Trivers 1974 [verify] |
| `conflict_zone` | `B` concave, `C` convex, `0 ≤ r`, parent optimum `x_p` and offspring optimum `x_o` with `x_p ≤ x_o` (a hypothesis; `offspring_prefers_more` supplies it): on `(0, x_p]` both valuations are non-decreasing; on `[x_p, x_o]` the parent's is non-increasing and the offspring's non-decreasing; on `[x_o, ∞)` both are non-increasing. Weak monotonicity only: with flat valuations every interval is trivially a "conflict zone" | PROVED | — |
| `quadratic_witness` | `B x = 2x − x²`, `C x = x`: the `r` optimum is `1 − r/2` (parent `1/2`, full-sibling offspring `3/4`, half-sibling offspring `7/8`) | ILLUSTRATION | — |

Assumptions used, exactly: the optimum is interior (`x > 0`); `B` is concave and `C` is
convex on `(0, ∞)`; both are differentiable at the stronger party's optimum; the marginal cost
to future offspring is positive there; and `0 ≤ r_sib < 1`. Not modelled: the offspring's own
future reproduction, a parent's uncertainty about paternity, and how a conflict is resolved
(who controls `x`).

THESIS (not proved): the familiar disputes over weaning, the timing of the next birth and
the share of household resources an older child can claim fall in this conflict zone. The
model says where disagreement is expected. It does not say how it is settled in any family
or society.

---

## 2. The Trivers–Willard threshold — `Anthro.Family.TriversWillard`

Assumptions, exactly:
* (A1) A son and a daughter cost the same. A share `s ∈ [0, 1]` of a fixed investment goes to
  sons.
* (A2) Offspring prospects depend on parental condition `c` only through `S c` (expected
  grandchildren through a son) and `D c` (through a daughter). Population-level returns to
  each sex are held fixed inside `S` and `D`; frequency dependence is not modelled.
* (A3) Sons' success varies more with condition: `S − D` is strictly increasing.
* (A4) `S − D` is continuous, and is negative at some condition and positive at another.

(A1) is built into `grandchildren`; (A3)–(A4) are hypotheses of `tw_threshold`; (A2) is not
formalised (it says what `S` and `D` stand for).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `grandchildren` | `s S c + (1 − s) D c` | DEFINITION | — |
| `allSons_optimal_iff` | All-sons investment maximises grandchildren over `s ∈ [0, 1]` iff `D c ≤ S c` | PROVED | — |
| `allSons_unique_optimum_iff` | All-sons investment is the unique maximiser iff `D c < S c` | PROVED | — |
| `tw_threshold` | Under (A3)–(A4) there is exactly one condition `c₀` with `S c₀ = D c₀`. Sons are worth strictly more iff `c > c₀`, strictly less iff `c < c₀` | BRIDGE | Trivers & Willard 1973, Science 179, 90–92 [verify] |
| `tw_sons_iff` | Given the threshold biconditional `hc₀` (as supplied by `tw_threshold`), all-sons investment is the unique optimum of `grandchildren` (the (A1) model) iff `c > c₀`. (A3)–(A4) are premises of `tw_threshold` only, not of this theorem | PROVED | Trivers & Willard 1973 [verify] |
| `tw_linear_threshold` | Linear prospects `S = aₛ + bₛ c`, `D = a_d + b_d c`, `bₛ > b_d`: `a_d + b_d c < aₛ + bₛ c` iff `(a_d − aₛ)/(bₛ − b_d) < c` (the equality `S c₀ = D c₀` at that point is not stated) | PROVED | — |

THESIS (not proved): in human societies where men's reproductive success depends more
steeply on wealth or status than women's, parents of high standing should favour sons and
parents of low standing daughters. The evidence on human birth ratios and on investment after
birth is mixed. The theorems fix the threshold logic given (A1), (A3) and (A4), not whether
the assumptions hold in a given society. (A2) is a modelling scope statement, not a Lean
hypothesis: it is not formalised.

---

## 3. The polygyny threshold — `Anthro.Family.PolygynyThreshold`

Model (DEFINITION): a woman chooses between being the only wife of a man holding resources
`q_u` and the second wife of a man holding resources `q_m`. Her fitness `F` is strictly
increasing in the resources available to her. As a co-wife she either receives a share `φ`
of `q_m` (share form), or pays an additive sharing cost `σ ≥ 0` (additive form).

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `polygyny_threshold_share` | Share form, `F` strictly increasing, any real `φ` (no range hypothesis): `F q_u < F (φ q_m)` iff `(1 − φ) q_m < q_m − q_u` | PROVED | — (not Orians' graphical threshold) |
| `polygyny_threshold_additive` | Additive form, with `F q* = F q_u + σ`: co-wife is strictly better iff `q_m > q*` | BRIDGE | Orians 1969, Am. Nat. 103, 589–603 [verify]; Verner & Willson 1966 [verify] |
| `threshold_nonneg` | With `σ ≥ 0`, the threshold resource level is at least `q_u` | PROVED | — |
| `polygyny_threshold_linear` | Linear `F = a + b q`, `b > 0`: co-wife is strictly better iff `q_m − q_u > σ / b` | PROVED | — |

Not modelled: the first wife's interests (she may lose from the second marriage), the man's
choice, kin who arrange or veto a marriage, and how women distribute themselves among men
when all choose at once.

THESIS (not proved): in societies where men hold heritable resources (land, herds) and
marriage involves bridewealth, resource inequality among men can make polygynous marriage
the better option for a woman or her kin, even after the cost of sharing. Whether a given
marriage system arises this way, rather than through men's or kin groups' control of
marriage, is an empirical question the model does not settle.

---

## 4. Potential reproductive rate and the operational sex ratio — `Anthro.Family.OperationalSexRatio`

Model (DEFINITION): there are `N_m` men and `N_f` women. Each conception takes one man and one
woman out of the mating pool, for times `T_m` and `T_f`. At a steady conception rate `M`, the
numbers available are `A = N − M T`. The one structural premise is that every conception
involves exactly one of each sex.

| Declaration | Statement in words | Label | Source |
|---|---|---|---|
| `available` | `N − M T` | DEFINITION | Clutton-Brock & Parker 1992, Q. Rev. Biol. 67, 437–456 [verify] |
| `osr_male_biased_iff` | More men than women are available iff `N_f − N_m < M (T_f − T_m)` | PROVED | — |
| `higher_prr_more_available` | Equal adult sex ratio, `M > 0`, `T_m > 0`, `T_f > 0`: men are in excess in the mating pool iff their potential reproductive rate is higher, `1/T_f < 1/T_m` | BRIDGE | Clutton-Brock & Parker 1992 [verify] (the operational sex ratio itself is from Emlen & Oring 1977, Science 197, 215–223 [verify]) |
| `competition_stronger` | With both pools non-empty and men in excess, available competitors per available partner exceed one for men and fall below one for women | PROVED | — |

Not attempted: the Bateman gradient (regression of reproductive success on number of mates).
The formal version above is the potential-reproductive-rate argument, not Bateman's.

THESIS (not proved): pregnancy and lactation make women's time out much longer than men's, so
in most human populations more men than women are available at any time. On this account,
competition among men for partners is the expected default, moderated by monogamy norms,
paternal care and the adult sex ratio.

---

## Declaration count

| Module | Theorems/lemmas | Definitions |
|---|---:|---:|
| `ParentOffspring` | 11 | 2 |
| `TriversWillard` | 5 | 1 |
| `PolygynyThreshold` | 4 | 0 |
| `OperationalSexRatio` | 3 | 1 |

Labels on the rows of this document: BRIDGE 5, PROVED 12, DEFINITION 3, ILLUSTRATION 1. Four
THESIS statements are in prose. Helper lemmas not listed in the tables:
`IsOptimum.isLocalMax`, `valuation_concave`, `lt_of_deriv_pos`, `monotoneOn_below`,
`antitoneOn_above`.
