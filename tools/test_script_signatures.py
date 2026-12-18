#!/usr/bin/env python3
"""Tests for tools/script_signatures.py (standard library only).

Run: python3 tools/test_script_signatures.py
"""

from __future__ import annotations

import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import script_signatures as ss  # noqa: E402

SEED = 20261218
ALPHA = [f"s{i}" for i in range(40)]
WEIGHTS = [1.0 / (r + 1) ** 0.7 for r in range(len(ALPHA))]
DETECT = 0.01  # p-value threshold; with 199 nulls the smallest p is 0.005


def background(rng: random.Random, n: int) -> list:
    return rng.choices(ALPHA, weights=WEIGHTS, k=n)


def planted_text(seed: int = SEED):
    """Background text with three planted signatures, each in its own stretch:
    a 30-cell lunar-style cycle repeated three times with one intercalated cell,
    a genealogy chain of 10 names with one linker, and a slot formula of 8 cells
    (frame 7) occurring 5 times with 5 different slot fillers."""
    rng = random.Random(seed)
    # (a) cycle: a 30-cell block, three copies, one extra cell inside the second copy.
    block = background(rng, 30)
    second = block[:17] + ["s7"] + block[17:]
    cycle = block + second + block
    # (b) chain: linker s3, names drawn without replacement from the rest.
    linker = "s3"
    names = rng.sample([a for a in ALPHA if a != linker], 10)
    chain = [x for nm in names for x in (nm, linker)][:-1]
    # (c) slot formula: frame a b c _ d e f g, slot fillers all different.
    frame_l = ["s11", "s23", "s5"]
    frame_r = ["s17", "s2", "s29", "s8"]
    fillers = ["s31", "s0", "s14", "s36", "s20"]
    formulas = [frame_l + [f] + frame_r for f in fillers]
    pieces = [background(rng, 250), cycle, background(rng, 250), chain,
              background(rng, 200)]
    for fm in formulas:
        pieces += [fm, background(rng, 120)]
    text = [x for p in pieces for x in p]
    return text, {"cycle_len": len(cycle), "chain_names": len(names)}


def seasonal_text(seed: int = SEED):
    """Two disjoint sign sets used in alternating seasons of 80-120 cells."""
    rng = random.Random(seed)
    a_set = ALPHA[:20]
    b_set = ALPHA[20:]
    text = []
    for k in range(10):
        pool = a_set if k % 2 == 0 else b_set
        text += rng.choices(pool, k=rng.randint(80, 120))
    return text


class TestKeyFree(unittest.TestCase):
    def test_canon_invariant_under_relabelling(self):
        rng = random.Random(SEED)
        text, _ = planted_text()
        for _ in range(5):
            self.assertEqual(ss.canon(text), ss.canon(ss.relabel(text, rng)))

    def test_every_score_invariant_under_relabelling(self):
        rng = random.Random(SEED + 1)
        fns = ss.scorers()
        for text in (planted_text()[0], seasonal_text(), background(rng, 400)):
            base = ss.score_all(text, ss.TEMPLATES, fns)
            for _ in range(3):
                rel = ss.score_all(ss.relabel(text, rng), ss.TEMPLATES, fns)
                self.assertEqual(base, rel)

    def test_analyse_reports_key_free(self):
        text, _ = planted_text()
        res = ss.analyse(text, ss.TEMPLATES, nulls=5, relabels=3, seed=SEED)
        for t, r in res["templates"].items():
            self.assertTrue(r["key_free"], t)


class TestInputAndNulls(unittest.TestCase):
    def test_read_lines_labels(self):
        toks, where = ss.read_lines(["# comment", "Aa1 1 2 3", "", "Aa2 4 5"], label=True)
        self.assertEqual(toks, ["1", "2", "3", "4", "5"])
        self.assertEqual(where, ["Aa1"] * 3 + ["Aa2"] * 2)
        toks, _ = ss.read_lines(["1-2.3", "4"], sep=r"[-.]")
        self.assertEqual(toks, ["1", "2", "3", "4"])

    def test_shuffles_preserve_frequencies(self):
        rng = random.Random(SEED)
        text, _ = planted_text()
        self.assertEqual(sorted(ss.shuffled(text, rng)), sorted(text))
        groups = [i // 100 for i in range(len(text))]
        sh = ss.shuffled(text, rng, groups)
        for g in set(groups):
            a = [x for x, h in zip(text, groups) if h == g]
            b = [x for x, h in zip(sh, groups) if h == g]
            self.assertEqual(sorted(a), sorted(b))


class TestTemplatesExact(unittest.TestCase):
    def test_cycle_exact(self):
        block = list("abcdefg")
        rec = block * 3
        score, d = ss.score_cycle(ss.canon(rec), 2, 10)
        self.assertEqual(d["period"], 7)
        self.assertEqual(score, 14)
        self.assertTrue(d["full_repeat"])

    def test_cycle_intercalated(self):
        block = list("abcdefghij")
        rec = list("zz") + block + block[:4] + ["X"] + block[4:] + block + list("yy")
        score, d = ss.score_cycle(ss.canon(rec), 2, 12)
        self.assertEqual(d["period"], 10)
        self.assertTrue(d["intercalated"])
        self.assertGreaterEqual(score, 19)

    def test_chain_exact(self):
        rec = list("pq") + list("aLbLcLdLe") + list("qp")
        score, d = ss.score_chain(ss.canon(rec))
        self.assertEqual(score, 5)

    def test_chain_needs_distinct_names(self):
        score, _ = ss.score_chain(ss.canon(list("aLbLaLb")))
        self.assertEqual(score, 2)

    def test_slot_exact(self):
        rec = list("abcXdef") + list("uvw") + list("abcYdef")
        score, d = ss.score_slot(ss.canon(rec), 7)
        self.assertEqual(score, 1)
        score0, _ = ss.score_slot(ss.canon(list("abcXdef") + list("abcXdef")), 7)
        self.assertEqual(score0, 0)  # identical blocks differ in no position

    def test_reciprocal_exact(self):
        # bigrams ab bx xb ba ax xa ab by yb ba: {a,b} min(2,2), {b,x}, {a,x}, {b,y} one each
        score, d = ss.score_reciprocal(ss.canon(list("abxbaxabyba")))
        self.assertEqual(score, 5)
        self.assertEqual(d["pairs"], 4)
        score1, _ = ss.score_reciprocal(ss.canon(list("abcdabcd")))
        self.assertEqual(score1, 0)  # a cycle with no return pair

    def test_regime_score_bounded_and_exact(self):
        rng = random.Random(SEED)
        for text in (seasonal_text(), background(rng, 500)):
            c = ss.canon(text)
            score, d = ss.score_regime(c)
            self.assertGreaterEqual(score, 0.0)
            self.assertLessEqual(score, 1.0)
            self.assertGreaterEqual(d["changes"], 0)
            self.assertAlmostEqual(score, 1 - d["changes"] / (len(c) - 1))
        # Two alphabets in two halves: one colour change is achievable.
        text = [f"a{i % 7}" for i in range(200)] + [f"b{i % 5}" for i in range(200)]
        score, d = ss.score_regime(ss.canon(text), restarts=12)
        self.assertEqual(d["changes"], 1)

    def test_section_exact(self):
        rec = list("xy") + list("abcd") * 3 + list("yx")
        score, d = ss.score_section(ss.canon(rec))
        self.assertGreaterEqual(score, 8)


class TestPlanted(unittest.TestCase):
    TEMPL = ("cycle", "chain", "slot")

    @classmethod
    def setUpClass(cls):
        cls.text, cls.meta = planted_text()
        cls.res = ss.analyse(cls.text, cls.TEMPL, nulls=199, relabels=3, seed=SEED)
        rng = random.Random(SEED + 7)
        cls.shuf = ss.shuffled(cls.text, rng)
        cls.res_shuf = ss.analyse(cls.shuf, cls.TEMPL, nulls=199, relabels=3, seed=SEED)

    def test_cycle_detected(self):
        r = self.res["templates"]["cycle"]
        self.assertEqual(r["detail"]["period"], 30)
        self.assertTrue(r["detail"]["full_repeat"])
        self.assertLessEqual(r["p_value"], DETECT)

    def test_chain_detected(self):
        r = self.res["templates"]["chain"]
        self.assertGreaterEqual(r["score"], self.meta["chain_names"])
        self.assertLessEqual(r["p_value"], DETECT)

    def test_slot_detected(self):
        r = self.res["templates"]["slot"]
        self.assertLessEqual(r["p_value"], DETECT)

    def test_shuffle_not_detected(self):
        for t in self.TEMPL:
            r = self.res_shuf["templates"][t]
            self.assertGreater(r["p_value"], DETECT, (t, r))

    def test_key_free(self):
        for res in (self.res, self.res_shuf):
            for t, r in res["templates"].items():
                self.assertTrue(r["key_free"], t)


class TestSeasonal(unittest.TestCase):
    def test_regime_detected_and_shuffle_not(self):
        text = seasonal_text()
        res = ss.analyse(text, ("regime",), nulls=49, relabels=2, seed=SEED)
        r = res["templates"]["regime"]
        self.assertTrue(r["key_free"])
        self.assertLessEqual(r["p_value"], 0.02)
        shuf = ss.shuffled(text, random.Random(SEED + 3))
        res_s = ss.analyse(shuf, ("regime",), nulls=49, relabels=2, seed=SEED)
        self.assertGreater(res_s["templates"]["regime"]["p_value"], 0.02)


if __name__ == "__main__":
    unittest.main(verbosity=2)
