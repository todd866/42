# How many departments must a promotion committee compare?

A manager can save money today by accepting a supplier's exclusive
control of AI records. Paying for portability lets the department
change course later. If those returns arrive before promotion decisions,
a portable project ranks first. If they arrive late, it ranks last.
An exclusive buyer ranks between the two.

Suppose there are n managers. They choose before seeing which returns
arrive. The committee awards a single promotion and splits ties uniformly.
The distribution of the n binary arrival indicators is fixed across choices.
Managers maximise their chance of promotion.

**Knowing every joint distribution on n−1 managers is enough to recover
all expected payoffs and every pure Nash equilibrium.** For n at least
three, even knowing every distribution on n−2 can leave the decision
of whether everyone buys portability unresolved. For four departments
this puts the dividing line between pairs and triples.

## Why one order disappears

If anyone buys exclusive service, the timing of that person's portable
project is irrelevant. When everyone buys portability the argument is
subtler. Take the alternating sum of one manager's prize over all binary
patterns, with opposite signs on patterns differing by one bit. Swapping
two managers leaves the sign unchanged and exchanges their prizes. Thus
every manager has the same alternating sum. The sums add to zero because
the total prize is always one. Each must therefore vanish.

For binary outcomes, two distributions agreeing on every marginal
omitting one coordinate can differ only by a multiple of that alternating
sign pattern. So the omitted interaction contributes zero to every
expected prize, even when the actual distribution treats managers
differently. This conclusion depends on the prize and tie rule.

## How one more omission can change the decision

Here is a construction for any n ≥ 3. For each pattern with k visible
returns, assign weight n+1 plus or minus (−1)ᵏ(n−2k). Use one sign
throughout each world. In both worlds add the following weight to the
all-late pattern.

    T = (n+1)(2ⁿ − 2n)/(n−1)

Each weight is positive. Summing over two omitted bits cancels the
perturbation because its consecutive values with coefficients 1, 2, 1
sum to zero. Hence the two worlds agree on every n−2 marginal and have
the same total weight Z = (n+1)2ⁿ + T.

If all managers buy portability, symmetry gives each a 1/n chance.
A lone exclusive buyer wins when all other returns are late. Only
the empty pattern and the pattern showing that buyer alone qualify.
Their combined weight is 2(n+1)+T ± 2. Dividing by Z gives 1/n ± 2/Z.
In one world switching pays, in the other it loses. The margin shrinks
rapidly with n. This is a worst-case identification result, not an
estimate of the size of an effect in firms.

## Proof boundary and reproduction

The Lean theorems in KPIReviewOrder prove the upper result, including
invariance of expected prizes and pure equilibria. For the lower result
Lean checks positivity, the cancellation identity, the baseline and
the scalar inequalities. The preceding written argument connects those
identities to normalised laws and the unilateral switch.

The standard-library Python replay checks the integer weights and
thresholds for n from 2 to 100, enumerates unilateral payoffs through
12 managers and checks 3,586 manager and choice combinations through
eight managers. At n = 2 the matched marginal is empty. These are
mathematical examples. The interpretation as AI procurement is a hypothesis.

From the repository root run `python3 tools/check_review_order.py`.
The [proof](../lean/FortyTwo/ReviewOrder/KPIReviewOrder.lean) and its
[theorem index](review_order.json) accompany the example.
