"""Committee coverage. Run from the repository root with Python 3 and Lean 4."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, gcd
from pathlib import Path
import subprocess


def rota(n, start, stride):
    return tuple((start + j*stride) % n for j in range(n))


def complete(n):
    return F(sum(len(set(rota(n, 0, d))) == n for d in range(1, n)), n-1)


def shock(n, q):
    return (1-q)*complete(n) + q*(complete(n-1)+complete(n+1))/2


def check_pairs(n, records, expected):
    counts = Counter()
    total = successes = 0
    for row in records:
        total += 1
        successes += len(set(row)) == n
        for j, (a, b) in enumerate(zip(row, row[1:])):
            counts[j, a, b] += 1
    assert F(successes, total) == expected
    for j, a, b in product(range(n-1), range(n), range(n)):
        assert counts[j, a, b]*n*(n-1) == (total if a != b else 0)


def main():
    for n in range(3, 7):
        check_pairs(n, (rota(n, x, d) for x in range(n) for d in range(1, n)), complete(n))
        check_pairs(n, permutations(range(n)), F(1))
        check_pairs(n, (x for x in product(range(n), repeat=n)
                        if all(a != b for a, b in zip(x, x[1:]))),
                    F(factorial(n-1), (n-1)**(n-1)))
    for n in range(3, 102):
        assert complete(n) == F(sum(gcd(n, d) == 1 for d in range(1, n)), n-1)
    for i in range(101):
        q = F(i, 100)
        assert shock(12, q)-shock(13, q) == (175*q-91)/143
    print("Perfect coverage under certain shocks, home sizes 4 through 100:",
          [n for n in range(4, 101) if shock(n, F(1)) == 1], flush=True)
    note = Path(__file__).resolve().parents[1] / "docs" / "ROTA_SHOCK.md"
    lean = note.read_text().split("```lean\n")[1].split("```")[0]
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=lean,
                   text=True, check=True)


if __name__ == "__main__":
    main()
