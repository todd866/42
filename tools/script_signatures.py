#!/usr/bin/env python3
"""Key-free signatures in an undeciphered record: scan, score and test against null models.

Companion to the Lean module `Unification.Anthro.Script.Signatures`
(`lean/Anthro/Script/Signatures.lean`) and to `docs/SCRIPT.md`, section "Signatures".
Standard library only.

Input: a sign sequence as tokens, one line per record line. Tokens are separated by whitespace
(or by the regular expression given with --sep). Blank lines and lines starting with '#' are
skipped. With --label the first token of each line is a line label and is dropped. Lines are
read in order and concatenated into one record.

Every score is computed on the first-occurrence form of the record (each sign replaced by the
rank of its first occurrence; Lean `canon`, `canon_map`), so every score is key-free by
construction: no score can depend on which label a transcriber gave a sign. The random
relabelling null re-checks this on every run.

Templates (Lean predicate in brackets):
  cycle     longest stretch repeating with some period p in [pmin, pmax], allowing one
            intercalated cell; score = number of matched cells [Calendar, Cycle, Periodic]
  chain     longest n0 L n1 L n2 ... with one linker L and distinct names; score = names
            [Chain, HasChain]
  slot      pairs of windows of length w that differ in exactly one position; score = pairs
            [Slot, SlotFormula]
  reciprocal  sum over sign pairs {A, B} of min(#AB, #BA); score = matched pairs
            [Reciprocal, pairCount, Balanced]
  regime    best two-colouring of the signs found by seeded local search, each colour holding at
            least --min-share of the tokens; score = 1 - (colour changes)/(N - 1)
            [TwoRegime, Seasons]
  section   longest stretch on which successor and predecessor are functions (a partial
            injective successor map); score = cells beyond the first pass through its signs
            [SectionCycle]

Null models:
  relabel   random bijection of the sign alphabet; every score must be unchanged
            (key-freeness check; Lean KeyFree, *_keyFree)
  shuffle   random permutation of the token positions, which preserves every sign frequency;
            p = (1 + #{null score >= observed}) / (1 + B). With --scope line the positions
            are permuted only within each input line, which also keeps every line's own
            sign frequencies (a stricter null for a corpus of several texts).
  Both nulls are weak: a frequency-preserving shuffle destroys every kind of sequential
  structure at once, so a small p says "not a bag of signs", not "this is a calendar".

Usage:
  python3 tools/script_signatures.py FILE [--sep REGEX] [--label] [--nulls B] [--seed S]
                                      [--templates cycle,chain,...] [--scope record|line]
                                      [--json]
"""

from __future__ import annotations

import argparse
import json
import random
import re
import sys
from collections import Counter, defaultdict
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple

TEMPLATES = ("cycle", "chain", "slot", "reciprocal", "regime", "section")

# 42 category each template comes from (the table in docs/SCRIPT.md, section "Signatures").
CATEGORY = {
    "cycle": "cyclic circulation / seasonal round (GIFTS.md Kula; PLEISTOCENE.md)",
    "chain": "descent and lineage (KINSHIP_ALGEBRA.md; PROPERTY.md inheritance)",
    "slot": "shared ritual formula as a code (RITUAL.md 4; Script.Unicity parallel passages)",
    "reciprocal": "gift and counter-gift (GIFTS.md; Anthro.Gifts)",
    "regime": "seasonal two-regime switching (GRAEBER_WENGROW.md)",
    "section": "section-system cycle (KINSHIP_ALGEBRA.md; KinshipAlgebra.Sections)",
}


# ---------------------------------------------------------------------------------------------
# Input


def read_lines(lines: Iterable[str], sep: Optional[str] = None,
               label: bool = False) -> Tuple[List[str], List[str]]:
    """Concatenate the tokens of all record lines, in order. Returns the tokens and, for each
    token, the label of its line (the first token with --label, else the line number)."""
    splitter = re.compile(sep) if sep else None
    tokens: List[str] = []
    where: List[str] = []
    for lineno, raw in enumerate(lines, 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        name = str(lineno)
        if label:
            parts = line.split(None, 1)
            if len(parts) < 2:
                continue
            name, line = parts
        toks = [t for t in (x.strip() for x in (splitter.split(line) if splitter
                                                else line.split())) if t]
        tokens.extend(toks)
        where.extend([name] * len(toks))
    return tokens, where


def read_record(lines: Iterable[str], sep: Optional[str] = None, label: bool = False) -> List[str]:
    """Concatenate the tokens of all record lines, in order."""
    return read_lines(lines, sep, label)[0]


def canon(seq: Sequence) -> List[int]:
    """First-occurrence form (Lean `canon`): sign -> rank of its first occurrence."""
    first: Dict[object, int] = {}
    out = []
    for s in seq:
        if s not in first:
            first[s] = len(first)
        out.append(first[s])
    return out


# ---------------------------------------------------------------------------------------------
# Scores. Each takes the first-occurrence form `c` (a list of ints) and returns
# (score, detail dict). Larger score = more of the pattern.


def score_cycle(c: Sequence[int], pmin: int = 2, pmax: int = 40) -> Tuple[float, dict]:
    """Longest stretch of cells t with c[t] == c[t+p], maximised over p, allowing one
    intercalated cell. If a cell x is inserted into a record of period p (Lean `Calendar`:
    l = u ++ x :: v with u ++ v periodic), the comparison c[t] == c[t+p] holds before the
    insertion, c[t] == c[t+p+1] holds while the copy straddles it, and c[t] == c[t+p] holds
    again after it (one cell, x itself, may be skipped). Matched cells >= p means at least two
    full blocks (Lean `Cycle`: 2p <= length)."""
    n = len(c)
    best = (0, 0, False, 0)  # matched, p, intercalated, start
    for p in range(max(1, pmin), min(pmax, n - 1) + 1):
        # States (length, start): a0 = A-run before any insertion, b1 = in the straddling
        # B-run, a2 = A-run after the insertion.
        a0 = (0, 0)
        b1 = (0, 0)
        b1_prev = (0, 0)  # b1 at t-2, so the inserted cell itself can be skipped
        a2 = (0, 0)
        for t in range(n - p):
            is_a = c[t] == c[t + p]
            is_b = t + p + 1 < n and c[t] == c[t + p + 1]
            n_a0 = (a0[0] + 1, a0[1] if a0[0] else t) if is_a else (0, 0)
            if is_b:
                src = max(a0, b1)
                n_b1 = (src[0] + 1, src[1] if src[0] else t)
            else:
                n_b1 = (0, 0)
            if is_a:
                src = max(a2, b1, b1_prev) if (b1[0] or b1_prev[0] or a2[0]) else (0, 0)
                n_a2 = (src[0] + 1, src[1]) if src[0] else (0, 0)
            else:
                n_a2 = (0, 0)
            b1_prev = b1
            a0, b1, a2 = n_a0, n_b1, n_a2
            # On ties prefer a plain cycle: a straddling run with no A-run before it is just
            # a plain cycle of period p + 1.
            if a0[0] > best[0] or (a0[0] == best[0] and a0[0] and best[2]):
                best = (a0[0], p, False, a0[1])
            for st in (b1, a2):
                if st[0] > best[0]:
                    best = (st[0], p, True, st[1])
    matched, p, inter, start = best
    return float(matched), {
        "period": p,
        "matched_cells": matched,
        "intercalated": inter,
        "start": start,
        "full_repeat": bool(p) and matched >= p,
    }


def score_chain(c: Sequence[int]) -> Tuple[float, dict]:
    """Longest n0 L n1 L ... n_{k-1}: one linker L, names pairwise distinct and != L."""
    n = len(c)
    best = (1 if n else 0, None, 0)  # names, linker, start
    for parity in (0, 1):
        # Walk name positions i = parity, parity+2, ...; linker positions i+1.
        i = parity
        while i < n:
            # Start a chain at name position i; extend greedily (two-pointer on distinctness).
            start = i
            names = [c[i]]
            seen = {c[i]}
            linker = c[i + 1] if i + 1 < n else None
            j = i
            while linker is not None and j + 2 < n and c[j + 1] == linker:
                nxt = c[j + 2]
                if nxt == linker:
                    break
                if nxt in seen:
                    # Restart just after the earlier occurrence of nxt.
                    break
                names.append(nxt)
                seen.add(nxt)
                j += 2
            if linker is not None and linker in seen:
                k = 1
            else:
                k = len(names)
            if k > best[0]:
                best = (k, linker, start)
            i += 2
    names, linker, start = best
    return float(names), {"names": names, "linker": linker, "start": start}


def score_slot(c: Sequence[int], w: int = 6) -> Tuple[float, dict]:
    """Number of pairs of length-w windows that differ in exactly one position (Lean `Slot`,
    frame of w-1 cells). A pair at Hamming distance 1 falls in exactly one masked bucket."""
    n = len(c)
    if n < w or w < 2:
        return 0.0, {"pairs": 0, "window": w, "best_bucket": 0}
    pairs = 0
    best_bucket = 0
    for s in range(w):
        buckets: Dict[tuple, Counter] = defaultdict(Counter)
        for i in range(n - w + 1):
            win = c[i:i + w]
            key = tuple(win[:s]) + tuple(win[s + 1:])
            buckets[key][win[s]] += 1
        for cnt in buckets.values():
            if len(cnt) < 2:
                continue
            tot = sum(cnt.values())
            same = sum(v * v for v in cnt.values())
            pr = (tot * tot - same) // 2
            pairs += pr
            best_bucket = max(best_bucket, len(cnt))
    return float(pairs), {"pairs": pairs, "window": w, "best_bucket": best_bucket}


def score_reciprocal(c: Sequence[int]) -> Tuple[float, dict]:
    """Sum over unordered pairs {A, B}, A != B, of min(#AB, #BA) (Lean `pairCount`)."""
    big = Counter(zip(c, c[1:]))
    total = 0
    npairs = 0
    for (a, b), v in big.items():
        if a < b:
            m = min(v, big.get((b, a), 0))
            if m:
                total += m
                npairs += 1
    return float(total), {"matched": total, "pairs": npairs}


def score_section(c: Sequence[int]) -> Tuple[float, dict]:
    """Longest window on which each sign has one successor and one predecessor; score =
    window length - distinct signs (cells after the first pass through its signs)."""
    n = len(c)
    if n == 0:
        return 0.0, {"length": 0, "distinct": 0, "start": 0}
    succ: Dict[int, Counter] = defaultdict(Counter)
    pred: Dict[int, Counter] = defaultdict(Counter)
    counts: Counter = Counter()
    conflicts = 0
    best = (0, 0, 0, 0)  # score, length, distinct, start
    left = 0
    counts[c[0]] += 1

    def add_pair(a: int, b: int) -> int:
        d = 0
        if succ[a][b] == 0 and len(succ[a]) >= 1:
            d += 1
        succ[a][b] += 1
        if pred[b][a] == 0 and len(pred[b]) >= 1:
            d += 1
        pred[b][a] += 1
        return d

    def remove_pair(a: int, b: int) -> int:
        d = 0
        succ[a][b] -= 1
        if succ[a][b] == 0:
            del succ[a][b]
            if len(succ[a]) >= 1:
                d += 1
        pred[b][a] -= 1
        if pred[b][a] == 0:
            del pred[b][a]
            if len(pred[b]) >= 1:
                d += 1
        return d

    for right in range(1, n):
        counts[c[right]] += 1
        conflicts += add_pair(c[right - 1], c[right])
        while conflicts > 0:
            conflicts -= remove_pair(c[left], c[left + 1])
            counts[c[left]] -= 1
            if counts[c[left]] == 0:
                del counts[c[left]]
            left += 1
        length = right - left + 1
        sc = length - len(counts)
        if sc > best[0]:
            best = (sc, length, len(counts), left)
    sc, length, distinct, start = best
    return float(sc), {"length": length, "distinct": distinct, "start": start}


def score_regime(c: Sequence[int], min_share: float = 0.2, restarts: int = 6,
                 seed: int = 0) -> Tuple[float, dict]:
    """Best balanced two-colouring of the signs, by seeded local search on the canonical sign
    ids: minimise colour changes along the record subject to each colour holding at least
    `min_share` of the tokens. Score = 1 - changes / (N - 1). The same search runs on every
    null record, so p-values are valid for the statistic as computed, optimal or not."""
    n = len(c)
    if n < 3:
        return 0.0, {"changes": 0, "segments": 1, "share": 0.0}
    freq = Counter(c)
    signs = sorted(freq)
    adj: Dict[int, Counter] = defaultdict(Counter)
    for a, b in zip(c, c[1:]):
        if a != b:
            adj[a][b] += 1
            adj[b][a] += 1
    lo = min_share * n
    rng = random.Random(seed)
    best_cut = None
    best_share = 0.0
    for _ in range(restarts):
        col = {s: rng.random() < 0.5 for s in signs}
        ones = sum(freq[s] for s in signs if col[s])
        # Repair balance greedily.
        order = signs[:]
        rng.shuffle(order)
        for s in order:
            if lo <= ones <= n - lo:
                break
            if ones < lo and not col[s]:
                col[s] = True
                ones += freq[s]
            elif ones > n - lo and col[s]:
                col[s] = False
                ones -= freq[s]
        if not (lo <= ones <= n - lo):
            continue
        # gain[s] = cut reduction if s flips.
        gain = {}
        for s in signs:
            g = 0
            for t, wgt in adj[s].items():
                g += wgt if col[t] != col[s] else -wgt
            gain[s] = g
        cut = sum(wgt for a in adj for b, wgt in adj[a].items() if a < b and col[a] != col[b])
        improved = True
        while improved:
            improved = False
            cand = sorted(signs, key=lambda s: (-gain[s], s))
            for s in cand:
                if gain[s] <= 0:
                    break
                new_ones = ones - freq[s] if col[s] else ones + freq[s]
                if not (lo <= new_ones <= n - lo):
                    continue
                cut -= gain[s]
                col[s] = not col[s]
                ones = new_ones
                gain[s] = -gain[s]
                for t, wgt in adj[s].items():
                    # Edge s-t was cut and is now uncut (same colours) or the reverse.
                    gain[t] += -2 * wgt if col[t] == col[s] else 2 * wgt
                improved = True
                break
        # Recompute the cut from scratch (guards the incremental bookkeeping).
        cut = sum(wgt for a in adj for b, wgt in adj[a].items() if a < b and col[a] != col[b])
        if best_cut is None or cut < best_cut:
            best_cut = cut
            best_share = min(ones, n - ones) / n
    if best_cut is None:
        return 0.0, {"changes": None, "segments": None, "share": 0.0}
    return 1.0 - best_cut / (n - 1), {
        "changes": best_cut,
        "segments": best_cut + 1,
        "share": round(best_share, 3),
    }


def scorers(args: Optional[argparse.Namespace] = None) -> Dict[str, Callable]:
    a = args
    pmin = getattr(a, "pmin", 2)
    pmax = getattr(a, "pmax", 40)
    w = getattr(a, "window", 6)
    share = getattr(a, "min_share", 0.2)
    restarts = getattr(a, "restarts", 6)
    return {
        "cycle": lambda c: score_cycle(c, pmin, pmax),
        "chain": score_chain,
        "slot": lambda c: score_slot(c, w),
        "reciprocal": score_reciprocal,
        "regime": lambda c: score_regime(c, share, restarts),
        "section": score_section,
    }


def score_all(tokens: Sequence, templates: Sequence[str],
              fns: Dict[str, Callable]) -> Dict[str, Tuple[float, dict]]:
    c = canon(tokens)
    return {t: fns[t](c) for t in templates}


# ---------------------------------------------------------------------------------------------
# Null models


def relabel(tokens: Sequence, rng: random.Random) -> List[str]:
    """Apply a random bijection of the sign alphabet (a random key)."""
    alphabet = sorted(set(tokens), key=str)
    images = [f"r{i}" for i in range(len(alphabet))]
    rng.shuffle(images)
    m = dict(zip(alphabet, images))
    return [m[t] for t in tokens]


def shuffled(tokens: Sequence, rng: random.Random,
             groups: Optional[Sequence] = None) -> list:
    """Random permutation of positions: every sign frequency is preserved. With `groups`
    (one group id per token, e.g. its line), positions are permuted only within each group,
    which also preserves every line's own sign frequencies."""
    out = list(tokens)
    if groups is None:
        rng.shuffle(out)
        return out
    idx: Dict[object, List[int]] = defaultdict(list)
    for i, g in enumerate(groups):
        idx[g].append(i)
    for g in sorted(idx, key=lambda g: idx[g][0]):
        pos = idx[g]
        vals = [out[i] for i in pos]
        rng.shuffle(vals)
        for i, v in zip(pos, vals):
            out[i] = v
    return out


# Lengths of the stretch a detail describes, for locating it in the input.
def _span(t: str, d: dict) -> int:
    if t == "cycle":
        return d["matched_cells"] + d["period"] + (1 if d["intercalated"] else 0)
    if t == "chain":
        return max(1, 2 * d["names"] - 1)
    if t == "section":
        return d["length"]
    return 0


def analyse(tokens: Sequence, templates: Sequence[str] = TEMPLATES, nulls: int = 199,
            relabels: int = 5, seed: int = 42,
            args: Optional[argparse.Namespace] = None,
            where: Optional[Sequence[str]] = None, scope: str = "record") -> dict:
    fns = scorers(args)
    rng = random.Random(seed)
    observed = score_all(tokens, templates, fns)
    # Key-freeness check: random relabellings must leave every score unchanged.
    keyfree = {t: True for t in templates}
    for _ in range(relabels):
        rel = score_all(relabel(tokens, rng), templates, fns)
        for t in templates:
            if rel[t] != observed[t]:
                keyfree[t] = False
    # Frequency-preserving shuffles: p-values.
    exceed = {t: 0 for t in templates}
    null_scores: Dict[str, List[float]] = {t: [] for t in templates}
    for _ in range(nulls):
        sh = score_all(shuffled(tokens, rng, where if scope == "line" else None),
                       templates, fns)
        for t in templates:
            null_scores[t].append(sh[t][0])
            if sh[t][0] >= observed[t][0]:
                exceed[t] += 1
    result = {
        "tokens": len(tokens),
        "signs": len(set(tokens)),
        "nulls": nulls,
        "relabellings": relabels,
        "seed": seed,
        "shuffle_scope": scope,
        "templates": {},
    }
    for t in templates:
        ns = sorted(null_scores[t])
        detail = dict(observed[t][1])
        span = _span(t, detail)
        if span and "start" in detail:
            st = detail["start"]
            excerpt = list(tokens[st:st + span])
            detail["excerpt"] = " ".join(map(str, excerpt[:60])) + (" ..." if span > 60 else "")
            if where is not None and st < len(where):
                detail["at"] = where[st]
        if t == "chain" and detail.get("linker") is not None:
            # Report the linker as its input label (the first-occurrence rank is key-free;
            # the label is shown only to locate the stretch).
            detail["linker"] = str(tokens[detail["start"] + 1])
        result["templates"][t] = {
            "category": CATEGORY[t],
            "score": observed[t][0],
            "detail": detail,
            "key_free": keyfree[t],
            "p_value": (1 + exceed[t]) / (1 + nulls),
            "null_median": ns[len(ns) // 2] if ns else None,
            "null_max": ns[-1] if ns else None,
        }
    return result


def render(result: dict) -> str:
    out = [
        f"tokens {result['tokens']}, sign types {result['signs']}, "
        f"shuffle nulls {result['nulls']}, relabellings {result['relabellings']}, "
        f"seed {result['seed']}, shuffle scope {result.get('shuffle_scope', 'record')}",
        f"{'template':<11} {'score':>9} {'null med':>9} {'null max':>9} {'p':>7} "
        f"{'key-free':>8}  detail",
    ]
    for t, r in result["templates"].items():
        def f(x):
            return "-" if x is None else (f"{x:.4f}" if isinstance(x, float) and t == "regime"
                                          else f"{x:g}")
        out.append(
            f"{t:<11} {f(r['score']):>9} {f(r['null_median']):>9} {f(r['null_max']):>9} "
            f"{r['p_value']:>7.4f} {'PASS' if r['key_free'] else 'FAIL':>8}  "
            + json.dumps(r["detail"], sort_keys=True)
        )
    return "\n".join(out)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("file", help="record file, one record line per line ('-' for stdin)")
    ap.add_argument("--sep", default=None, help="token separator regex (default: whitespace)")
    ap.add_argument("--label", action="store_true", help="first token of each line is a label")
    ap.add_argument("--nulls", type=int, default=199)
    ap.add_argument("--relabels", type=int, default=5)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--templates", default=",".join(TEMPLATES))
    ap.add_argument("--pmin", type=int, default=2)
    ap.add_argument("--pmax", type=int, default=40)
    ap.add_argument("--window", type=int, default=6)
    ap.add_argument("--min-share", dest="min_share", type=float, default=0.2)
    ap.add_argument("--restarts", type=int, default=6)
    ap.add_argument("--scope", choices=("record", "line"), default="record",
                    help="shuffle null: permute positions across the record or within lines")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    templates = [t.strip() for t in args.templates.split(",") if t.strip()]
    bad = [t for t in templates if t not in TEMPLATES]
    if bad:
        ap.error(f"unknown templates: {bad}")
    fh = sys.stdin if args.file == "-" else open(args.file, encoding="utf-8")
    with fh:
        tokens, where = read_lines(fh, args.sep, args.label)
    if not tokens:
        ap.error("no tokens read")
    result = analyse(tokens, templates, args.nulls, args.relabels, args.seed, args,
                     where=where, scope=args.scope)
    print(json.dumps(result, indent=2, sort_keys=True) if args.json else render(result))
    return 0 if all(r["key_free"] for r in result["templates"].values()) else 1


if __name__ == "__main__":
    sys.exit(main())
