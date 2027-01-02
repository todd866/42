"""Two levels of imitation, no size ceiling. Python 3.12 standard library."""
from collections import Counter
from random import Random
from statistics import median
from pathlib import Path
import subprocess


def meeting(r, genes, book, shock):
    k = len(genes)
    seats = list(range(k))
    if shock < 0 and k > 2:
        seats.pop(r.randrange(k))
    if shock > 0:
        seats.insert(r.randrange(k+1), r.randrange(k))
    n = len(seats)
    x = r.randrange(n)
    seen = {x}
    turns = [genes[seats[x]]]
    last = 0
    for _ in range(n-1):
        d = turns[-1]
        if d == -1:
            d = last
        step = 1+(d-1) % (n-1) if d else r.randrange(1, n)
        y = (x+step) % n
        if book and y in seen:
            y = r.choice([a for a in range(n) if a not in seen])
        last = (y-x) % n
        x = y
        seen.add(x)
        turns.append(genes[seats[x]])
    return len(seen), turns


def run(seed, pair=1, fee=2, start=4, weather=False, geometry=True,
        rounds=400, width=96, setup=64, within=True):
    r = Random(seed)
    teams = [([0]*start, False) for _ in range(width)]
    sizes, traits = Counter(), Counter()
    for t in range(rounds):
        shift = r.choice((-1, 1)) if weather else 0
        candidates, weights = [], []
        for genes, book in teams:
            voices, turns = meeting(r, genes, book, shift)
            n = len(turns)
            bill = setup+n+pair*n*(n-1)/2+fee*n*book
            weights.append(voices/bill)
            candidates.append((genes, book, turns))
            if t >= rounds-100:
                sizes[len(genes)] += 1
                traits['book'] += book
                traits['seats'] += len(genes)
                traits['repeat'] += genes.count(-1)
                traits['draw'] += genes.count(0)
                traits['unit'] += genes.count(1)
                traits['heard'] += voices
                traits['active'] += n
        teams = []
        for genes, book, turns in r.choices(candidates, weights=weights, k=width):
            child = genes.copy()
            donors = turns if within else genes
            child[r.randrange(len(child))] = r.choice(donors)
            m = r.random()
            if m < .05:
                child.insert(r.randrange(len(child)+1), r.choice(donors))
            elif m < .10 and len(child) > 2:
                child.pop(r.randrange(len(child)))
            if geometry and r.random() < .10:
                child[r.randrange(len(child))] = r.randrange(-1, len(child))
            if r.random() < .02:
                book = not book
            teams.append((child, book))
    return sizes, traits


def report(name, **opts):
    data = [run(seed, **opts) for seed in range(12)]
    sizes = sum((row[0] for row in data), Counter())
    a = sum((row[1] for row in data), Counter())
    means = [sum(k*v for k, v in s.items())/s.total() for s, _ in data]
    print(name, 'means min/median/max', *(round(x, 2) for x in
          (min(means), median(means), max(means))), 'modes', sizes.most_common(3),
          'book/draw/repeat/unit/coverage', *(round(x, 3) for x in
          (a['book']/sizes.total(), a['draw']/a['seats'], a['repeat']/a['seats'],
           a['unit']/a['seats'], a['heard']/a['active'])), flush=True)


if __name__ == '__main__':
    import sys
    if "--check" in sys.argv:
        for n in range(2, 40):
            for shock in (-1, 0, 1):
                for d in (-1, 0, 1, 2, n):
                    count, turns = meeting(Random(n), [d]*n, True, shock)
                    assert count == len(turns) == max(2, n+shock)
                count, turns = meeting(Random(n), [1]*n, False, shock)
                assert count == len(turns)
        note = Path(__file__).resolve().parents[1] / "docs" / "ROTA_EVOLUTION.md"
        lean = note.read_text().split("```lean\n")[1].split("```")[0]
        subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                       input=lean, text=True, check=True)
        sys.exit(0)
    for label, cfg in [('base', {}), ('cheap pairs', dict(pair=.25)),
                       ('dear pairs', dict(pair=4)), ('free list', dict(fee=0)),
                       ('costly list', dict(fee=8)), ('shocks', dict(weather=True)),
                       ('large founder', dict(start=20)), ('linear', dict(pair=0)),
                       ('uniform imitation', dict(within=False)),
                       ('fresh draws only', dict(geometry=False))]:
        report(label, **cfg)
