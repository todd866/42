"""Committee channel evolution, Python 3.12 standard library."""
from collections import Counter
from random import Random
from statistics import median
from pathlib import Path
import subprocess
import sys


def meeting(r, rows, clerk, shift, rng, delay, slots, tolerance, retry):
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
    lag = elapsed = collisions = failures = attempts = 0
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
        degree = 1 if len(row) == 1 else len(choices)
        for _ in range(1+retry):
            attempts += 1
            if delay:
                elapsed += delay*rng.randrange(3)
            # Other eligible contacts independently claim a uniform reply slot.
            if slots and degree > 1 and rng.random() >= (1-1/slots)**(degree-1):
                collisions += 1
            elif tolerance is not None:
                lag += rng.choice((-1, 1))
                if abs(lag) <= tolerance:
                    break
                failures += 1
                lag = 0
            else:
                break
            elapsed += 1  # timeout before retry or abandonment
        else:
            break
        x = y
        seen.add(x)
        donors.append(rows[active[x]])
    return n, len(seen), donors, elapsed, collisions, failures, attempts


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


def run(seed, weather=False, delay=1, slots=8, tolerance=3, retry=0,
        checkpoints=(400,), width=96):
    r = Random(seed)
    rng = Random(10000+seed)
    teams = [([(1, 2, 3)]*4, False) for _ in range(width)]
    result = {}
    for t in range(1, max(checkpoints)+1):
        if t % 100 == 1:
            sizes, stats = Counter(), Counter()
        shift = r.choice((-1, 1)) if weather else 0
        pool, weights = [], []
        collect = any(s-100 < t <= s for s in checkpoints)
        for rows, clerk in teams:
            n, u, donors, ticks, col, lost, tries = meeting(
                r, rows, clerk, shift, rng, delay, slots, tolerance, retry)
            k = len(rows)
            pool.append((rows, donors, clerk))
            weights.append(u/(64+n+2*n*clerk+ticks))
            if collect:
                sizes[k] += 1
                stats['n'] += n
                stats['u'] += u
                stats['k'] += k
                stats['ticks'] += ticks
                stats['col'] += col
                stats['lost'] += lost
                stats['tries'] += tries
        if t in checkpoints:
            result[t] = sizes, stats
        teams = [mutate(r, *item, True, False)
                 for item in r.choices(pool, weights=weights, k=width)]
    return result


def report(label, **opts):
    runs = [run(seed, **opts) for seed in range(12)]
    for t in runs[0]:
        s = sum((a[t][0] for a in runs), Counter())
        b = sum((a[t][1] for a in runs), Counter())
        means = [a[t][1]['k']/a[t][0].total() for a in runs]
        modes = [max(sorted(a[t][0]), key=a[t][0].get) for a in runs]
        assert s.total() == 12*96*100
        print(label, t, s.most_common(3), 'median, coverage, ticks, collisions, losses',
              *(round(z, 3) for z in (median(means), b['u']/b['n'], b['ticks']/s.total(),
                                      b['col']/b['tries'], b['lost']/b['tries'])),
              'run modes', modes, flush=True)


def primary():
    for weather in [False, True]:
        report('shocks' if weather else 'stable', weather=weather, checkpoints=(400, 1000))
    for h in (2, 4, 6):
        report('tolerance'+str(h), tolerance=h)
    report('retry', retry=1)


def controls():
    report('delay only', slots=0, tolerance=None)
    report('collision only', delay=0, tolerance=None)
    report('drift only', delay=0, slots=0)
    report('slots4', slots=4)
    report('slots16', slots=16)
    report('double delay', delay=2)


def ring():
    # Counts of surviving timing walks and total delay sequences at each depth.
    from fractions import Fraction as F
    phase = Counter({0: 1})
    delays = Counter({0: 1})
    history = []
    best = F(0)
    k = 1
    values = {}
    while F(16, 64+k) >= best:
        k += 1
        nxt = Counter()
        for z, count in phase.items():
            for direction in (-1, 1):
                if abs(z+direction) <= 3:
                    nxt[z+direction] += count
        lost = 2*phase.total()-nxt.total()
        phase = nxt
        lag = Counter()
        for d, count in delays.items():
            for increment in range(3):
                lag[d+increment] += count
        delays = lag
        history.append((lost, lag))
        # A failure on attempt j leaves j voices, plus a timeout tick.
        value = sum(F(j*lost*count, (64+k+d+1)*6**j)
                    for j, (lost, dist) in enumerate(history, 1) if lost
                    for d, count in dist.items())
        value += sum(F(k*phase.total()*count, (64+k+d)*6**(k-1))
                     for d, count in delays.items())
        values[k] = value
        best = max(best, value)
    assert [n for n, v in values.items() if v == best] == [24]
    assert F(16, 64+k) < best and k == 61
    print("ring winners", [n for n, v in values.items() if v == best],
          "last checked", k, "rate", float(best))


def check():
    for n in range(2, 51):
        for shift in (-1, 0, 1):
            for clerk in (False, True):
                size, u, turns, ticks, col, lost, tries = meeting(
                    Random(n), [(1,)]*n, clerk, shift, Random(n), 0, 0, None, 0)
                assert u == size == len(turns) == max(2, n+shift)
                assert not (ticks or col or lost) and tries == size-1
    for slots, tol, col, lost in [(1, None, 2, 0), (0, 0, 0, 2)]:
        outcome = meeting(Random(1), [(1, 2)]*3, False, 0, Random(1), 0, slots, tol, 1)
        assert outcome[1] == 1 and outcome[3:] == (2, col, lost, 2)
    ring()
    note = Path(__file__).resolve().parents[1] / "docs" / "ROTA_CHANNEL.md"
    lean = note.read_text().split("```lean\n")[1].split("```")[0]
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
                   input=lean, text=True, check=True)


if __name__ == '__main__':
    if '--check' in sys.argv:
        check()
    elif '--followup' in sys.argv:
        for weather in (False, True):
            report('tight shocks' if weather else 'tight stable', weather=weather,
                   tolerance=2, checkpoints=(1000,))
    elif '--controls' in sys.argv:
        controls()
    else:
        primary()
