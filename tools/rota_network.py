"""Committee contact evolution, Python 3.12 standard library."""
from collections import Counter
from random import Random
from statistics import median
from pathlib import Path
import subprocess
import sys


def meeting(r, rows, clerk, shift):
    k = len(rows)
    active = list(range(k))
    if shift < 0 and k > 2:
        active.pop(r.randrange(k))
    if shift > 0:
        active.insert(r.randrange(k+1), r.randrange(k))
    n = len(active)
    x = r.randrange(n)
    seen = {x}
    donors = [rows[active[x]]]
    for _ in range(n-1):
        row = donors[-1]
        if not row:
            break
        # Duplicate targets after resizing count once.
        if len(row) == 1:
            y = (x+1+(row[0]-1) % (n-1)) % n
            if clerk and y in seen:
                break
        else:
            choices = sorted({(x+1+(d-1) % (n-1)) % n for d in row})
            if clerk:
                choices = [y for y in choices if y not in seen]
            if not choices:
                break
            y = r.choice(choices)
        x = y
        seen.add(x)
        donors.append(rows[active[x]])
    return n, len(seen), donors


def mutate(r, rows, donors, clerk, within, complete):
    child = rows.copy()
    sources = donors if within else rows
    child[r.randrange(len(child))] = r.choice(sources)
    u = r.random()
    if u < .05:
        child.insert(r.randrange(len(child)+1), r.choice(sources))
    elif u < .10 and len(child) > 2:
        child.pop(r.randrange(len(child)))
    k = len(child)
    if complete:
        child = [tuple(range(1, k))]*k
    elif r.random() < .10:
        i = r.randrange(k)
        row = set(child[i])
        if not row or r.random() < .5:
            row.add(r.randrange(1, k))
        else:
            row.remove(r.choice(sorted(row)))
        child[i] = tuple(sorted(row))
    return child, clerk ^ (r.random() < .02)


def run(seed, weather=False, start=4, within=True, complete=False, fee=2,
        checkpoints=(400, 1000), width=96, setup=64, pair=0, neutral=False):
    r = Random(seed)
    teams = [([tuple(range(1, start))]*start, False) for _ in range(width)]
    result = {}
    for t in range(1, max(checkpoints)+1):
        if t % 100 == 1:
            sizes, stats = Counter(), Counter()
        shift = r.choice((-1, 1)) if weather else 0
        pool, weights = [], []
        for rows, clerk in teams:
            n, u, donors = meeting(r, rows, clerk, shift)
            k = len(rows)
            pool.append((rows, donors, clerk))
            bill = setup+n+fee*n*clerk
            if pair:
                bill += pair*n*(n-1)/2
            weights.append(1 if neutral else u/bill)
            if any(s-100 < t <= s for s in checkpoints):
                sizes[k] += 1
                stats['clerk'] += clerk
                stats['n'] += n
                stats['u'] += u
                stats['k'] += k
                if complete:
                    stats['edges'] += k*(k-1)
                else:
                    stats['edges'] += sum(len({(d-1) % (k-1) for d in row}) for row in rows)
        if t in checkpoints:
            result[t] = sizes, stats
        teams = [mutate(r, *item, within, complete)
                 for item in r.choices(pool, weights=weights, k=width)]
    return result


def report(label, **opts):
    runs = [run(seed, **opts) for seed in range(12)]
    for t in runs[0]:
        s = sum((a[t][0] for a in runs), Counter())
        b = sum((a[t][1] for a in runs), Counter())
        means = [a[t][1]['k']/a[t][0].total() for a in runs]
        assert s.total() == 12*96*100
        print(label, t, 'modes', s.most_common(3), 'min/median/max size, degree, clerk, coverage',
              *(round(z, 3) for z in (min(means), median(means), max(means),
                 b['edges']/b['k'], b['clerk']/s.total(), b['u']/b['n'])), flush=True)


def experiment():
    report('stable')
    report('attendance', weather=True)
    report('larger founder', start=20, checkpoints=(400,))
    report('uniform imitation', within=False, checkpoints=(400,))
    report('free clerk', fee=0, checkpoints=(400,))
    report('complete', complete=True, checkpoints=(400,))


def controls():
    report('neutral teams', neutral=True, checkpoints=(400,))
    report('pair charge', pair=1, checkpoints=(400,))
    report('pair charge and shocks', pair=1, weather=True, checkpoints=(400,))


def check():
    for n in range(2, 61):
        for shift in [-1, 0, 1]:
            for clerk in [False, True]:
                k, voices, turns = meeting(Random(n), [(1,)]*n, clerk, shift)
                assert k == voices == len(turns) == max(2, n+shift)
                assert meeting(Random(n), [()]*n, clerk, shift)[1] == 1
            whole = [tuple(range(1, n))]*n
            assert meeting(Random(n), whole, True, 0)[1] == n
        assert meeting(Random(n), [(2,)]*n, False, 0)[1] == (
            n//2 if n > 2 and n % 2 == 0 else n)
    note = Path(__file__).resolve().parents[1] / "docs" / "ROTA_NETWORK.md"
    lean = note.read_text().split("```lean\n")[1].split("```")[0]
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                   input=lean, text=True, check=True)


if __name__ == '__main__':
    if "--check" in sys.argv:
        check()
    elif "--controls" in sys.argv:
        controls()
    else:
        experiment()
