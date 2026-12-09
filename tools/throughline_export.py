#!/usr/bin/env python3
"""Export every theorem of the 42 Lean libraries as a training record.

Pure extraction from the repository: nothing is paraphrased or generated.
Each line of `data/throughline/pairs.jsonl` is one theorem:

  name        fully qualified Lean name
  module      Lean module; `domain` its domain tag (see tools/depgraph.py)
  path, line  source location
  statement   the Lean statement text (signature up to `:=`, comments removed)
  docstring   the `/-- ... -/` docstring above it, verbatim (null if none)
  label       the label from the docs table row if there is one, else the label word
              opening the docstring (PROVED, BRIDGE, CONDITIONAL, ...), else null
  label_source  "doc", "docstring" or null
  doc         {file, line, words, label} for the docs/*.md table row naming the
              theorem, or null when no row names it
  uses_cross_domain    theorems in other domains this proof refers to (by name)
  used_by_cross_domain theorems in other domains whose proofs refer to it

Usage: python3 tools/throughline_export.py [--repo PATH] [--out PATH]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import depgraph  # noqa: E402

LABELS = ["PROVED-WEAKER", "PROVED", "BRIDGE", "CONDITIONAL", "DEFINITION",
          "ILLUSTRATION", "NAMED PREMISE", "THESIS", "CONJECTURE", "WITNESS"]
LABEL_RE = re.compile(r"\b(" + "|".join(re.escape(x) for x in LABELS) + r")\b")


def statement_of(decl, code_lines) -> str:
    text = []
    for line in code_lines[decl.start:decl.stop]:
        cut = line.find(":=")
        if cut >= 0:
            text.append(line[:cut])
            break
        w = re.search(r"\bwhere\b", line)
        if w:
            text.append(line[:w.start()])
            break
        text.append(line)
    s = " ".join(t.strip() for t in text)
    return re.sub(r"\s+", " ", s).strip()


def docstring_of(decl, raw_lines):
    i = decl.start - 1
    while i >= 0 and (raw_lines[i].strip() == "" or raw_lines[i].lstrip().startswith("@[")
                      or raw_lines[i].lstrip().startswith("omit ")):
        i -= 1
    if i < 0 or not raw_lines[i].rstrip().endswith("-/"):
        return None
    j = i
    while j >= 0 and "/--" not in raw_lines[j]:
        if "/-" in raw_lines[j] and "/--" not in raw_lines[j] and j != i:
            return None
        j -= 1
    if j < 0:
        return None
    body = "\n".join(raw_lines[j:i + 1]).strip()
    body = body[body.index("/--") + 3:]
    body = body[:body.rindex("-/")]
    return body.strip()


def split_row(line: str) -> list[str]:
    line = line.strip()
    if line.startswith("|"):
        line = line[1:]
    if line.endswith("|"):
        line = line[:-1]
    cells, cur, tick = [], "", False
    for ch in line:
        if ch == "`":
            tick = not tick
        if ch == "|" and not tick:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += ch
    cells.append(cur.strip())
    return cells


def doc_rows(repo: Path):
    """Map backticked declaration names in docs tables to their rows."""
    rows = defaultdict(list)
    files = sorted((repo / "docs").glob("*.md")) + [p for p in (
        repo / "UNIFICATION.md", repo / "STRUCTURE_CATALOGUE.md") if p.exists()]
    for f in files:
        lines = f.read_text(encoding="utf-8").splitlines()
        header = None
        for k, line in enumerate(lines):
            if not line.strip().startswith("|"):
                header = None
                continue
            cells = split_row(line)
            if header is None:
                header = [c.lower() for c in cells]
                continue
            if all(re.fullmatch(r":?-{2,}:?", c) for c in cells if c):
                continue
            name_col = next((i for i, h in enumerate(header) if "declaration" in h or "lean" in h
                             or h in ("theorem", "name")), None)
            words_col = next((i for i, h in enumerate(header) if "statement" in h or "claim" in h
                              or "words" in h or "what" in h), None)
            label_col = next((i for i, h in enumerate(header) if h.startswith("label")
                              or h.startswith("status")), None)
            if name_col is None or name_col >= len(cells):
                continue
            names = re.findall(r"`([^`]+)`", cells[name_col])
            words = cells[words_col] if words_col is not None and words_col < len(cells) else None
            label = cells[label_col] if label_col is not None and label_col < len(cells) else None
            for nm in names:
                nm = nm.strip().split(" ")[0]
                rows[nm].append({
                    "file": str(f.relative_to(repo)), "line": k + 1,
                    "words": words, "label": label,
                })
    return rows


def find_row(rows, name: str, module_path: str, suffix_count, doc_text):
    """The docs row naming this theorem, or None.

    A row written with a qualified suffix that names only this declaration is accepted.
    A row written with an ambiguous short name (several declarations share it) is accepted
    only if its docs file names this module's file or folder; otherwise None."""
    parts = name.split(".")
    stem = Path(module_path).stem
    folder = Path(module_path).parent.name
    best = None
    for k in range(len(parts)):
        suffix = ".".join(parts[k:])
        for r in rows.get(suffix, []):
            text = doc_text[r["file"]]
            local = ("%s.lean" % stem) in text or ("/%s/" % folder) in text or (
                "%s/" % folder) in text
            unique = suffix_count.get(suffix, 0) == 1
            if not (unique or local):
                continue
            key = (0 if k < len(parts) - 1 else 1, 0 if local else 1, r["file"], r["line"])
            if best is None or key < best[0]:
                best = (key, r)
    return best[1] if best else None


def label_word(text):
    if not text:
        return None
    m = LABEL_RE.search(text)
    return m.group(1) if m else None


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args(argv)
    repo = args.repo.resolve()
    out = args.out or repo / "data/throughline/pairs.jsonl"
    mods, nodes, edges, theorem_edges = depgraph.build(repo)
    dom = {n["id"]: n["domain"] for n in nodes}
    decl_module = {}
    for m in mods.values():
        for d in m.decls:
            decl_module.setdefault(d.name, m.name)
    uses_x = defaultdict(set)
    used_by_x = defaultdict(set)
    for a, b in theorem_edges:
        uses_x[a].add(b)
        used_by_x[b].add(a)
    rows = doc_rows(repo)
    suffix_count = defaultdict(int)
    for m in mods.values():
        for d in m.decls:
            ps = d.name.split(".")
            for k in range(len(ps)):
                suffix_count[".".join(ps[k:])] += 1
    doc_text = {}
    for lst in rows.values():
        for r in lst:
            if r["file"] not in doc_text:
                doc_text[r["file"]] = (repo / r["file"]).read_text(encoding="utf-8")

    def tag(n):
        mod = decl_module.get(n)
        return {"name": n, "module": mod, "domain": dom.get(mod)}

    records = []
    for name in sorted(mods):
        m = mods[name]
        if m.upstream:
            continue
        raw_lines = m.raw.splitlines()
        code_lines = m.code.splitlines()
        rel = str(m.path.relative_to(repo))
        for d in m.decls:
            if d.kind != "theorem":
                continue
            doc = docstring_of(d, raw_lines)
            row = find_row(rows, d.name, rel, suffix_count, doc_text)
            lab_doc = label_word(row["label"]) if row and row.get("label") else None
            lab_src = None
            if doc:
                m0 = LABEL_RE.match(doc.lstrip("*").strip())
                lab_src = m0.group(1) if m0 else None
            records.append({
                "name": d.name,
                "module": name,
                "domain": dom.get(name),
                "path": rel,
                "line": d.line,
                "statement": statement_of(d, code_lines),
                "docstring": doc,
                "label": lab_doc or lab_src,
                "label_source": "doc" if lab_doc else ("docstring" if lab_src else None),
                "doc": row,
                "uses_cross_domain": [tag(x) for x in sorted(uses_x.get(d.name, ()))],
                "used_by_cross_domain": [tag(x) for x in sorted(used_by_x.get(d.name, ()))],
            })
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("w", encoding="utf-8") as fh:
        for r in records:
            fh.write(json.dumps(r, ensure_ascii=False, sort_keys=False) + "\n")
    n_doc = sum(1 for r in records if r["doc"])
    n_lab = sum(1 for r in records if r["label"])
    n_x = sum(1 for r in records if r["uses_cross_domain"] or r["used_by_cross_domain"])
    by_label = defaultdict(int)
    for r in records:
        by_label[r["label"] or "none"] += 1
    print(json.dumps({"records": len(records), "with_doc_row": n_doc, "with_label": n_lab,
                      "with_cross_domain_links": n_x, "by_label": dict(sorted(by_label.items())),
                      "bytes": out.stat().st_size}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
