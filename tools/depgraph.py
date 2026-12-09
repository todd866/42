#!/usr/bin/env python3
"""Module and theorem cross-reference graph for the 42 Lean libraries.

Pure Python: it reads `.lean` source files and nothing else.

* Module graph: one node per module under `lean/` (and, when the Lake
  checkout of the upstream `whole` package is present, one node per upstream
  module that a 42 module imports or uses). Edges are `import` lines.
* Theorem graph: an approximation by name references. A declaration `d` in
  module `M` uses declaration `e` in module `N != M` when an identifier in the
  comment-stripped text of `d` resolves to `e`. Resolution is conservative:
  `N` must be `M` or in the transitive imports of `M`, and the identifier must
  resolve through the current namespace, an `open`ed namespace, or the root.

Writes `data/throughline/graph.json` (sorted, so re-runs diff cleanly) and
prints a short report: isolated modules and the domain-to-domain link matrix.

Usage: python3 tools/depgraph.py [--repo PATH] [--out PATH] [--quiet]
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from collections import defaultdict
from pathlib import Path

UPSTREAM_REL = Path("lean/.lake/packages/whole/lean/mathlib")
UPSTREAM_ROOTS = ("Whole", "Unification", "Games", "Speculative", "NeuroImaging", "Vendor")
UPSTREAM = "upstream-9/4"

DOMAINS = [
    "anthro", "economics", "law", "games", "literature", "ethics",
    "bridge", "core", UPSTREAM,
]

# --------------------------------------------------------------------------
# Lexing


def strip_comments(source: str) -> str:
    """Blank out comments and string literals, keeping line structure.

    Same algorithm as `lean/verify.sh`."""
    tokens = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    delimiters = re.compile(r"/-|-/")
    parts = []
    end = 0
    while match := tokens.search(source, end):
        parts.append(source[end:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                marker = delimiters.search(source, end)
                if marker is None:
                    end = len(source)
                    break
                end = marker.end()
                depth += 1 if marker[0] == "/-" else -1
            parts.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        else:
            parts.append(re.sub(r"[^\n]", " ", match[0]))
    return "".join(parts) + source[end:]


IDENT = re.compile(r"[^\W\d][\w'!?.]*")
DECL = re.compile(
    r"^(?P<indent>[ \t]*)(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\b"
    r"(?:\s+(?P<name>[^\s:({\[⦃]+))?"
)
NAMESPACE = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
END = re.compile(r"^end\b(?:\s+\S+)?\s*$")
OPEN = re.compile(r"^\s*(?:open|export)\s+(?:scoped\s+)?([^\n]*)")
IMPORT = re.compile(r"^\s*import\s+(\S+)")
BLOCK_START = re.compile(r"^\S")  # a top-level line ends the previous declaration

# --------------------------------------------------------------------------
# Parsing


class Decl:
    __slots__ = ("name", "kind", "module", "line", "body", "ns", "opens", "start", "stop")

    def __init__(self, name, kind, module, line, ns, opens, start):
        self.name, self.kind, self.module, self.line = name, kind, module, line
        self.ns, self.opens, self.start = ns, opens, start
        self.stop = start
        self.body = ""


class Module:
    def __init__(self, name: str, path: Path, upstream: bool):
        self.name = name
        self.path = path
        self.upstream = upstream
        self.imports: list[str] = []
        self.decls: list[Decl] = []
        self.raw = ""
        self.code = ""


def module_name(root: Path, path: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def parse_module(mod: Module) -> None:
    raw = mod.path.read_text(encoding="utf-8")
    code = strip_comments(raw)
    mod.raw, mod.code = raw, code
    lines = code.splitlines()
    stack: list[tuple[str, str]] = []  # ("ns"|"sec", name)
    opens: set[str] = set()
    current: Decl | None = None

    def ns_now() -> str:
        return ".".join(n for k, n in stack if k == "ns")

    for i, line in enumerate(lines):
        m = IMPORT.match(line)
        if m:
            mod.imports.append(m.group(1))
            continue
        m = NAMESPACE.match(line)
        if m:
            stack.append(("ns", m.group(1)))
            if current is not None:
                current.stop = i
            current = None
            continue
        m = END.match(line)
        if m:
            if stack:
                stack.pop()
            if current is not None:
                current.stop = i
            current = None
            continue
        m = SECTION.match(line)
        if m and not DECL.match(line):
            stack.append(("sec", m.group(1)))
            if current is not None:
                current.stop = i
            current = None
            continue
        m = OPEN.match(line)
        if m:
            body = m.group(1).split(" in ")[0]
            body = re.sub(r"\([^)]*\)|hiding.*|renaming.*", " ", body)
            for tok in body.split():
                if IDENT.fullmatch(tok):
                    opens.add(tok)
                    ns = ns_now()
                    if ns:
                        opens.add(ns + "." + tok)
            continue
        m = DECL.match(line)
        if m and m.group("indent") == "":
            kind = m.group("kind")
            name = m.group("name")
            if kind == "instance" and (not name or name.startswith(("(", ":", "["))):
                name = None
            if current is not None:
                current.stop = i
            current = None
            if name:
                name = name.rstrip(":")
                full = name[len("_root_."):] if name.startswith("_root_.") else (
                    (ns_now() + "." + name) if ns_now() else name)
                current = Decl(full, "theorem" if kind == "lemma" else kind,
                               mod.name, i + 1, ns_now(), set(opens), i)
                mod.decls.append(current)
            continue
        if current is not None and BLOCK_START.match(line) and not line.startswith(("|", "where", "deriving")):
            current.stop = i
            current = None
    if current is not None:
        current.stop = len(lines)
    for d in mod.decls:
        d.body = "\n".join(lines[d.start:max(d.stop, d.start + 1)])
        if d.stop <= d.start:
            d.stop = d.start + 1


# --------------------------------------------------------------------------
# Domains


def domain_of(name: str, upstream: bool) -> str:
    if upstream:
        return UPSTREAM
    head = name.split(".")[0]
    if head == "Throughline":
        return "bridge"
    if head == "Signalling":
        return "games"
    if head == "Anthro":
        return "anthro"
    if head == "Ethics":
        return "ethics"
    if head == "FortyTwo":
        parts = name.split(".")
        sub = parts[1] if len(parts) > 1 else ""
        if sub in ("Economics", "PoliticalEconomy"):
            return "economics"
        if sub == "Law":
            return "law"
        if sub == "Literature":
            return "literature"
        if sub in ("Bridge", "Catalogue"):
            return "bridge"
        if sub == "GraeberWengrow":
            return "anthro"
        if sub == "Traditions":
            return "ethics"
        return "core"
    return "core"


def subdomain_of(name: str) -> str:
    parts = name.split(".")
    return ".".join(parts[:2]) if len(parts) > 1 else parts[0]


# --------------------------------------------------------------------------
# Graph


def load(repo: Path):
    lean = repo / "lean"
    mods: dict[str, Module] = {}
    for p in sorted(lean.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        name = module_name(lean, p)
        mods[name] = Module(name, p, upstream=False)
    up = repo / UPSTREAM_REL
    if up.is_dir():
        for root in UPSTREAM_ROOTS:
            for p in sorted(list(up.glob(root + ".lean")) + list((up / root).rglob("*.lean"))):
                name = module_name(up, p)
                if name not in mods:
                    mods[name] = Module(name, p, upstream=True)
    for m in mods.values():
        parse_module(m)
    return mods


def transitive_imports(mods):
    memo: dict[str, set[str]] = {}

    def go(n, seen):
        if n in memo:
            return memo[n]
        out: set[str] = set()
        m = mods.get(n)
        if m is None:
            return out
        for i in m.imports:
            if i in mods and i not in seen:
                out.add(i)
                out |= go(i, seen | {i})
        memo[n] = out
        return out

    for n in mods:
        go(n, {n})
    return memo


def build(repo: Path):
    mods = load(repo)
    closure = transitive_imports(mods)
    # suffix index over every declaration
    index: dict[str, list[Decl]] = defaultdict(list)
    by_name: dict[str, Decl] = {}
    for m in mods.values():
        for d in m.decls:
            by_name.setdefault(d.name, d)
            parts = d.name.split(".")
            for k in range(len(parts)):
                index[".".join(parts[k:])].append(d)

    uses: dict[tuple[str, str], set[tuple[str, str]]] = defaultdict(set)
    for m in mods.values():
        if m.upstream:
            continue
        visible = closure.get(m.name, set()) | {m.name}
        for d in m.decls:
            prefixes = [""]
            ns_parts = d.ns.split(".") if d.ns else []
            for k in range(len(ns_parts), 0, -1):
                prefixes.append(".".join(ns_parts[:k]))
            prefixes += sorted(d.opens)
            seen_tok = set()
            for tok in IDENT.findall(d.body):
                tok = tok.rstrip(".")
                if tok in seen_tok:
                    continue
                seen_tok.add(tok)
                cands = index.get(tok)
                if not cands:
                    continue
                hits = []
                for c in cands:
                    if c.module not in visible or c.name == d.name:
                        continue
                    for pre in prefixes:
                        if (pre + "." + tok if pre else tok) == c.name:
                            hits.append(c)
                            break
                if len({c.name for c in hits}) != 1:
                    continue  # unresolved or ambiguous: count nothing
                c = hits[0]
                if c.module != m.name:
                    uses[(m.name, c.module)].add((d.name, c.name))

    # which upstream modules are reached at all
    used_up = set()
    for m in mods.values():
        if m.upstream:
            continue
        for i in m.imports:
            if i in mods and mods[i].upstream:
                used_up.add(i)
    for (src, dst) in uses:
        if mods[dst].upstream:
            used_up.add(dst)

    nodes = []
    keep = {n for n, m in mods.items() if not m.upstream} | used_up
    for n in sorted(keep):
        m = mods[n]
        n_thm = sum(1 for d in m.decls if d.kind == "theorem")
        nodes.append({
            "id": n,
            "domain": domain_of(n, m.upstream),
            "group": subdomain_of(n),
            "path": str(m.path.relative_to(repo)) if not m.upstream else str(m.path.relative_to(repo / UPSTREAM_REL)),
            "upstream": m.upstream,
            "aggregator": (not m.upstream) and (len(m.decls) == 0),
            "declarations": len(m.decls),
            "theorems": n_thm,
        })
    node_by_id = {x["id"]: x for x in nodes}

    edges = []
    for n in sorted(keep):
        m = mods[n]
        if m.upstream:
            continue
        for i in sorted(set(m.imports)):
            if i in node_by_id:
                edges.append({"source": n, "target": i, "kind": "import"})
    for (src, dst) in sorted(uses):
        pairs = sorted(uses[(src, dst)])
        used = sorted({b for _, b in pairs})
        edges.append({
            "source": src, "target": dst, "kind": "uses",
            "count": len(pairs),
            "used": used,
            "used_theorems": [b for b in used if by_name.get(b) is not None
                              and by_name[b].kind == "theorem"],
        })
    theorem_edges = sorted(
        [a, b] for (s, t), ps in uses.items() for (a, b) in ps
        if node_by_id[s]["domain"] != node_by_id[t]["domain"])
    return mods, nodes, edges, theorem_edges


def analyse(nodes, edges, exclude_prefix: str | None = None):
    node_by_id = {x["id"]: x for x in nodes}

    def active(n):
        x = node_by_id[n]
        if x["aggregator"] or n.endswith("Audit"):
            return False
        if exclude_prefix and n.startswith(exclude_prefix):
            return False
        return True

    matrix = {a: {b: 0 for b in DOMAINS} for a in DOMAINS}
    matrix_kind = {k: {a: {b: 0 for b in DOMAINS} for a in DOMAINS} for k in ("import", "uses")}
    cross = defaultdict(set)
    for e in edges:
        s, t = e["source"], e["target"]
        if not (active(s) and (active(t) or node_by_id[t]["upstream"])):
            continue
        ds, dt = node_by_id[s]["domain"], node_by_id[t]["domain"]
        if ds == dt:
            continue
        matrix[ds][dt] += 1
        matrix_kind[e["kind"]][ds][dt] += 1
        cross[s].add(t)
        cross[t].add(s)
    isolated = sorted(
        n["id"] for n in nodes
        if not n["upstream"] and active(n["id"]) and not cross.get(n["id"]))
    pairs = []
    core_domains = [d for d in DOMAINS if d not in ("core",)]
    for i, a in enumerate(core_domains):
        for b in core_domains[i + 1:]:
            pairs.append((matrix[a][b] + matrix[b][a], a, b))
    pairs.sort()
    return {
        "matrix": matrix,
        "matrix_by_kind": matrix_kind,
        "isolated": isolated,
        "weakest_pairs": [{"domains": [a, b], "links": k} for k, a, b in pairs],
    }


STOP = {"of", "the", "a", "an", "is", "eq", "iff", "le", "lt", "ge", "gt", "ne", "pos", "neg",
         "nonneg", "def", "mk", "zero", "one", "two", "sum", "mul", "add", "sub", "div",
         "and", "or", "not", "to", "on", "in", "with", "by", "for", "at", "of", "is"}


def words(name: str) -> set[str]:
    last = name.split(".")[-1]
    parts = re.split(r"_|(?<=[a-z])(?=[A-Z])|\d+|'", last)
    return {p.lower() for p in parts if len(p) > 2 and p.lower() not in STOP}


def spine(mods, nodes, edges, exclude_prefix: str | None = None):
    """The spine is the upstream `whole` package.

    For every 42 module: the shortest import path to an upstream module, and the shortest
    chain of theorem uses (edges whose used declarations include a theorem, not only
    definitions or structures) ending at an upstream theorem.

    Status (one per module):
      theorem-spine  a chain of theorem uses reaches an upstream theorem;
      import-spine   an import chain reaches upstream, but no theorem-use chain does;
      gap            no import path to upstream. A gap module is flagged `bridged` when a
                     `Throughline` bridge (itself on the theorem spine) uses its
                     declarations; the module's own imports are unchanged.
    """
    node_by_id = {x["id"]: x for x in nodes}
    imp = defaultdict(set)
    thm = defaultdict(set)
    used_by = defaultdict(set)
    for e in edges:
        if exclude_prefix and (e["source"].startswith(exclude_prefix)):
            continue
        if e["kind"] == "import":
            imp[e["source"]].add(e["target"])
        else:
            used_by[e["target"]].add(e["source"])
            if e.get("used_theorems"):
                thm[e["source"]].add(e["target"])

    def bfs(start, adj):
        prev = {start: None}
        queue = [start]
        while queue:
            nxt = []
            for n in queue:
                for t in sorted(adj.get(n, ())):
                    if t in prev:
                        continue
                    prev[t] = n
                    if node_by_id.get(t, {}).get("upstream"):
                        path = [t]
                        while prev[path[-1]] is not None:
                            path.append(prev[path[-1]])
                        return list(reversed(path))
                    nxt.append(t)
            queue = nxt
        return None

    # vocabulary of upstream modules, for the cheapest-connection hint;
    # hints are drawn from upstream modules that some 42 module already reaches
    up_vocab = {}
    for n, m in mods.items():
        if m.upstream and m.decls and n in node_by_id:
            v = set()
            for d in m.decls:
                v |= words(d.name)
            up_vocab[n] = v
    df = defaultdict(int)
    for v in up_vocab.values():
        for w in v:
            df[w] += 1
    n_up = max(len(up_vocab), 1)
    idf = {w: math.log(n_up / c) for w, c in df.items() if c <= max(2, n_up // 20)}

    rows = {}
    local = [x for x in nodes if not x["upstream"] and not x["aggregator"]
             and not x["id"].endswith("Audit")
             and not (exclude_prefix and x["id"].startswith(exclude_prefix))]
    for x in local:
        n = x["id"]
        rows[n] = {"import_path": bfs(n, imp), "theorem_path": bfs(n, thm)}
    for x in local:
        n = x["id"]
        r = rows[n]
        r["status"] = ("theorem-spine" if r["theorem_path"] else
                       "import-spine" if r["import_path"] else "gap")
        r["bridged_by"] = sorted(
            b for b in used_by.get(n, ())
            if node_by_id[b]["domain"] == "bridge" and b.startswith("Throughline")
            and bfs(b, thm)) if r["status"] == "gap" else []
    gaps = []
    for x in local:
        n = x["id"]
        r = rows[n]
        if r["status"] != "gap":
            continue
        group = ".".join(n.split(".")[:-1])
        sibling = any(rows[o]["import_path"] for o in rows
                      if o != n and ".".join(o.split(".")[:-1]) == group)
        vocab = set()
        for d in mods[n].decls:
            vocab |= words(d.name)
        best, score, shared = None, 0.0, []
        for u, v in sorted(up_vocab.items()):
            s = {w for w in vocab & v if w in idf}
            sc = sum(idf[w] for w in s)
            if sc > score:
                best, score, shared = u, sc, sorted(s, key=lambda w: (-idf[w], w))
        gaps.append({
            "module": n, "domain": x["domain"],
            "bridged_by": r["bridged_by"],
            "sibling_on_spine": sibling,
            "nearest_upstream": best, "shared_words": shared[:12], "score": round(score, 2),
        })
    gaps.sort(key=lambda g: (not g["bridged_by"], not g["sibling_on_spine"], -g["score"],
                             g["module"]))
    for i, g in enumerate(gaps, 1):
        g["rank"] = i
    counts = defaultdict(int)
    for r in rows.values():
        counts[r["status"]] += 1
        if r["bridged_by"]:
            counts["gap-bridged"] += 1
    by_domain = defaultdict(lambda: defaultdict(int))
    for n, r in rows.items():
        by_domain[node_by_id[n]["domain"]][r["status"]] += 1
        if r["bridged_by"]:
            by_domain[node_by_id[n]["domain"]]["gap-bridged"] += 1
    return {
        "counts": dict(sorted(counts.items())),
        "by_domain": {d: dict(sorted(v.items())) for d, v in sorted(by_domain.items())},
        "modules": dict(sorted(rows.items())),
        "gaps": gaps,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--update-doc", action="store_true",
                    help="rewrite the generated block of docs/THROUGHLINE.md")
    args = ap.parse_args(argv)
    repo = args.repo.resolve()
    out = args.out or repo / "data/throughline/graph.json"
    mods, nodes, edges, theorem_edges = build(repo)
    full = analyse(nodes, edges)
    before = analyse(nodes, edges, exclude_prefix="Throughline")
    sp = spine(mods, nodes, edges)
    sp_before = spine(mods, nodes, edges, exclude_prefix="Throughline")
    local = [n for n in nodes if not n["upstream"]]
    stats = {
        "modules_42": len(local),
        "modules_42_non_aggregator": sum(1 for n in local if not n["aggregator"]),
        "modules_upstream_reached": sum(1 for n in nodes if n["upstream"]),
        "declarations_42": sum(n["declarations"] for n in local),
        "theorems_42": sum(n["theorems"] for n in local),
        "import_edges": sum(1 for e in edges if e["kind"] == "import"),
        "use_edges": sum(1 for e in edges if e["kind"] == "uses"),
        "cross_domain_theorem_uses": len(theorem_edges),
        "isolated": len(full["isolated"]),
        "isolated_without_throughline": len(before["isolated"]),
        "spine": sp["counts"],
        "spine_without_throughline": sp_before["counts"],
    }
    doc = {
        "about": "Module import graph and name-reference theorem graph of the 42 Lean "
                 "libraries, generated by tools/depgraph.py from source text.",
        "domains": DOMAINS,
        "stats": stats,
        "nodes": nodes,
        "edges": edges,
        "theorem_edges_cross_domain": theorem_edges,
        "analysis": full,
        "analysis_without_throughline": before,
        "spine": sp,
        "spine_without_throughline": {"counts": sp_before["counts"],
                                      "by_domain": sp_before["by_domain"]},
    }
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(doc, indent=1, ensure_ascii=False, sort_keys=False) + "\n", encoding="utf-8")
    if args.update_doc:
        update_doc(repo / "docs/THROUGHLINE.md", doc)
    if not args.quiet:
        print(json.dumps(stats, indent=1))
        print("\nDomain-to-domain links (row uses/imports column; imports + theorem uses):")
        print(render_matrix(full["matrix"]))
        print("\nIsolated modules (%d):" % len(full["isolated"]))
        for n in full["isolated"]:
            print("  " + n)
        print("\nWeakest domain pairs:")
        for p in full["weakest_pairs"][:10]:
            print("  %-12s %-12s %d" % (p["domains"][0], p["domains"][1], p["links"]))
        print("\nSpine status by domain:")
        for d, v in sp["by_domain"].items():
            print("  %-11s %s" % (d, v))
        print("\nSpine gaps, cheapest first (%d):" % len(sp["gaps"]))
        for g in sp["gaps"]:
            print("  %3d %-48s sib=%s %s %s" % (g["rank"], g["module"], int(g["sibling_on_spine"]),
                                             g["nearest_upstream"], g["shared_words"][:5]))
    return 0


BEGIN = "<!-- BEGIN GENERATED by tools/depgraph.py --update-doc -->"
END_MARK = "<!-- END GENERATED -->"


def render_doc(doc) -> str:
    st, an, sp = doc["stats"], doc["analysis"], doc["spine"]
    out = [BEGIN, ""]
    out.append("### Counts")
    out.append("")
    out.append("| Measure | Value |")
    out.append("|---|---|")
    for k in ("modules_42", "modules_42_non_aggregator", "modules_upstream_reached",
              "declarations_42", "theorems_42", "import_edges", "use_edges",
              "cross_domain_theorem_uses", "isolated", "isolated_without_throughline"):
        out.append("| `%s` | %s |" % (k, st[k]))
    out.append("")
    out.append("### Spine status by domain")
    out.append("")
    out.append("`theorem-spine`: a chain of theorem uses (not only definitions) leads to an "
               "upstream theorem. `import-spine`: an import chain reaches upstream but no "
               "theorem-use chain does. `gap`: no import path to upstream at all. "
               "`gap-bridged`: a gap module whose declarations a `Throughline` bridge uses "
               "together with upstream theorems; its own imports are unchanged, so it is "
               "still counted as a gap.")
    out.append("")
    out.append("| Domain | theorem-spine | import-spine | gap | of which gap-bridged |")
    out.append("|---|---|---|---|---|")
    for d, v in sp["by_domain"].items():
        out.append("| %s | %d | %d | %d | %d |" % (
            d, v.get("theorem-spine", 0), v.get("import-spine", 0), v.get("gap", 0),
            v.get("gap-bridged", 0)))
    out.append("")
    out.append("### Domain-to-domain link matrix")
    out.append("")
    out.append("Rows link to columns. A cell counts module pairs joined by an import or by "
               "a theorem use (each kind counted once per pair).")
    out.append("")
    out.append(render_matrix(an["matrix"]))
    out.append("")
    out.append("Weakest pairs (no link in either direction): " + ", ".join(
        "%s–%s" % tuple(p["domains"]) for p in an["weakest_pairs"] if p["links"] == 0) + ".")
    out.append("")
    out.append("### Isolated modules (%d)" % len(an["isolated"]))
    out.append("")
    out.append("No import or theorem use to or from another domain.")
    out.append("")
    groups = defaultdict(list)
    for n in an["isolated"]:
        groups[".".join(n.split(".")[:-1])].append(n.split(".")[-1])
    for g in sorted(groups):
        out.append("- `%s`: %s" % (g, ", ".join(groups[g])))
    out.append("")
    out.append("### Spine gaps, cheapest first (%d)" % len(sp["gaps"]))
    out.append("")
    out.append("Every module with no import path to upstream. Rank: already bridged first, "
               "then a sibling module in the same folder that imports the spine (an import "
               "away), then shared rare vocabulary with an upstream module that 42 already "
               "reaches (a hint, not a proof of fit).")
    out.append("")
    out.append("| # | Module | Bridged by | Sibling on spine | Nearest upstream module (vocabulary) | Shared words |")
    out.append("|---|---|---|---|---|---|")
    for g in sp["gaps"]:
        out.append("| %d | `%s` | %s | %s | %s | %s |" % (
            g["rank"], g["module"],
            ", ".join("`%s`" % b for b in g["bridged_by"]) or "—",
            "yes" if g["sibling_on_spine"] else "no",
            ("`%s`" % g["nearest_upstream"]) if g["nearest_upstream"] else "—",
            ", ".join(g["shared_words"][:6])))
    out.append("")
    out.append("### Shortest import path to the spine (modules that have one)")
    out.append("")
    for n, r in sp["modules"].items():
        if r["import_path"]:
            out.append("- `%s`: %s" % (n, " → ".join("`%s`" % x for x in r["import_path"][1:])))
    out.append("")
    out.append(END_MARK)
    return "\n".join(out)


def update_doc(path: Path, doc) -> None:
    text = path.read_text(encoding="utf-8") if path.exists() else ""
    block = render_doc(doc)
    if BEGIN in text and END_MARK in text:
        pre = text[:text.index(BEGIN)]
        post = text[text.index(END_MARK) + len(END_MARK):]
        text = pre + block + post
    else:
        text = text.rstrip() + "\n\n" + block + "\n"
    path.write_text(text, encoding="utf-8")


def render_matrix(matrix) -> str:
    short = {UPSTREAM: "9/4"}
    cols = DOMAINS
    head = "| from \\ to | " + " | ".join(short.get(c, c) for c in cols) + " |"
    sep = "|---" * (len(cols) + 1) + "|"
    rows = [head, sep]
    for r in DOMAINS:
        if r == UPSTREAM:
            continue
        rows.append("| " + r + " | " + " | ".join(str(matrix[r][c]) if r != c else "·" for c in cols) + " |")
    return "\n".join(rows)


if __name__ == "__main__":
    sys.exit(main())
