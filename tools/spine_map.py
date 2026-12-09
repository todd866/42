#!/usr/bin/env python3
"""One-page spine map from foundations to law.

Stage membership is the chain in the module docstring below. Everything else is
computed: import lines from `tools/depgraph.py` on the current `lean/` tree, and
theorem uses from that resolution plus `data/throughline/graph.json` (the `whole`
checkout is not required). The markdown is written to `docs/SPINE_MAP.md`.

Usage: python3 tools/spine_map.py [--repo PATH] [--check]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path

import depgraph

WHOLE_PREFIXES = ("Unification.", "Games.", "Whole.", "Speculative.", "NeuroImaging.", "Vendor.")

# The chain, low to high. A module is in the first stage whose predicate matches.
STAGES = (
    ("geometry", "dimension and branching geometry"),
    ("measure", "measurement as a block-diagonal cut"),
    ("causal", "causal order and time"),
    ("codes", "saturation and codes"),
    ("games", "games and cooperation"),
    ("law", "law and ethics"),
)

GEOMETRY_IDS = {
    "Unification.Anthro.Nested",
    "Unification.Alignment.Readout",
    "Anthro.SocialStructure.NestedLayers",
    "Anthro.SocialStructure.LayerRatios",
    "Anthro.Scaling.Layers",
    "Anthro.Scaling.FlatBound",
    "Anthro.Scaling.MeasuredFlat",
    "Anthro.Multilevel.DeepStructure",
    "Anthro.Multilevel.FlatVsTiered",
    "Throughline.Segmentary",
    "Anthro.Swarm.Readout",
    "Whole.CutsVsWhole",
}
MEASURE_IDS = {
    "Unification.MeasurementCentre",
    "Unification.NeuroMeasure",
    "Unification.Landauer",
    "FortyTwo.Bridge.Quantum",
    "FortyTwo.Economics.Hardening.Concentration",
    "Anthro.PoliticalEconomy.SynchronyPrimitive",
}
CAUSAL_IDS = {
    "Unification.CausalTime",
    "Unification.TimeFromReversibleWhole",
    "Signalling.Resolution",
}
CODE_IDS = {
    "Anthro.Scaling.Codes",
    "Anthro.PoliticalEconomy.ChannelSaturation",
    "Anthro.PoliticalEconomy.DebtCodeLayer",
    "FortyTwo.Economics.Hardening.Saturation",
}

IDENT = re.compile(r"[^\W\d][\w'!?.]*")
PORT = re.compile(r"ported with attribution|Ported from|not imported|UPSTREAM-MOVE", re.I)
MODULE_PATH = re.compile(r"`((?:[A-Za-z]+/)+[A-Za-z0-9_]+\.lean)`")
MODULE_DOT = re.compile(r"`((?:[A-Z][A-Za-z0-9]*\.)+[A-Za-z0-9_]+)`")
FORBIDDEN = ("sorry", "admit", "native_decide")


def stage_of(name: str) -> str | None:
    if name.startswith("FortyTwo.Law") or name.startswith("Ethics") or name == "FortyTwo.Bridge.Ethics":
        return "law"
    if name.startswith("Signalling.Games") or name.startswith("Games.") or name == "Games":
        return "games"
    if name.startswith("Anthro.Codes") or name in CODE_IDS or name.startswith("Unification.Saturation"):
        return "codes"
    if name in CAUSAL_IDS or "CausalTime" in name:
        return "causal"
    if name in MEASURE_IDS:
        return "measure"
    if name in GEOMETRY_IDS:
        return "geometry"
    return None


def path_to_module(path: str) -> str:
    for root in ("Whole/", "Unification/", "Games/", "Speculative/", "NeuroImaging/", "Vendor/"):
        at = path.rfind(root)
        if at >= 0:
            path = path[at:]
            break
    return path[:-5].replace("/", ".") if path.endswith(".lean") else path


def keep_module(name: str) -> bool:
    """A citation is a module, not a declaration, when each component is a module name."""
    parts = name.split(".")
    if not parts or any(not p or not p[0].isupper() for p in parts):
        return False
    if name in GEOMETRY_IDS or name in MEASURE_IDS or name in CAUSAL_IDS or name in CODE_IDS:
        return True
    if parts[0] in {"Unification", "Whole", "Games"} and len(parts) <= 2:
        return True
    return False


def is_whole(name: str) -> bool:
    return name.startswith(WHOLE_PREFIXES)


def load_graph(repo: Path) -> dict:
    return json.loads((repo / "data/throughline/graph.json").read_text(encoding="utf-8"))


def import_adj(mods):
    adj = defaultdict(set)
    nodes = set(mods)
    for m in mods.values():
        for target in m.imports:
            if target in mods or is_whole(target):
                nodes.add(target)
                adj[m.name].add(target)
    for src, targets in WHOLE_IMPORTS.items():
        if src not in nodes:
            continue
        for target in targets:
            nodes.add(target)
            adj[src].add(target)
    return nodes, adj


def shortest(adj, srcs, dsts):
    dsts = set(dsts)
    srcs = set(srcs)
    prev = {s: None for s in srcs}
    queue = deque(sorted(srcs))
    while queue:
        node = queue.popleft()
        for target in sorted(adj.get(node, ())):
            if target in prev:
                continue
            prev[target] = node
            if target in dsts and target not in srcs:
                path = [target]
                while prev[path[-1]] is not None:
                    path.append(prev[path[-1]])
                return list(reversed(path))
            queue.append(target)
    return None


def closure_of(mods):
    memo = {}

    def go(name, seen):
        if name in memo:
            return memo[name]
        out = set()
        mod = mods.get(name)
        if mod is None:
            memo[name] = out
            return out
        for target in mod.imports:
            if target in mods and target not in seen:
                out.add(target)
                out |= go(target, seen | {target})
        memo[name] = out
        return out

    for name in mods:
        go(name, {name})
    return memo


def decl_index(mods):
    index = defaultdict(list)
    for mod in mods.values():
        for decl in mod.decls:
            parts = decl.name.split(".")
            for k in range(len(parts)):
                index[".".join(parts[k:])].append(decl)
    return index


def local_uses(mods, index, closure, sources, targets):
    """depgraph's resolver, restricted to uses whose target module is in `targets`."""
    targets = set(targets)
    hits = []
    for name in sources:
        mod = mods.get(name)
        if mod is None:
            continue
        visible = closure.get(name, set()) | {name}
        for decl in mod.decls:
            prefixes = [""]
            ns_parts = decl.ns.split(".") if decl.ns else []
            for k in range(len(ns_parts), 0, -1):
                prefixes.append(".".join(ns_parts[:k]))
            prefixes += sorted(decl.opens)
            seen = set()
            for tok in IDENT.findall(decl.body):
                tok = tok.rstrip(".")
                if tok in seen:
                    continue
                seen.add(tok)
                cands = index.get(tok)
                if not cands:
                    continue
                found = []
                for cand in cands:
                    if cand.module not in visible or cand.name == decl.name:
                        continue
                    for pre in prefixes:
                        if (pre + "." + tok if pre else tok) == cand.name:
                            found.append(cand)
                            break
                if len({c.name for c in found}) != 1:
                    continue
                cand = found[0]
                if cand.module in targets:
                    hits.append((decl, cand))
    return hits


def token_in_theorem(mod, used_name: str):
    last = used_name.split(".")[-1]
    if len(last) < 8 and used_name not in mod.raw:
        return []
    pat = re.compile(rf"\b{re.escape(last)}\b")
    return [d for d in mod.decls if d.kind == "theorem" and (used_name in d.body or pat.search(d.body))]


# Imports inside `whole` that this tree cannot see. Verified at pin 094c15cc:
# `Unification.Signalling.Record` imports `Unification.TimeFromReversibleWhole`.
WHOLE_IMPORTS = {
    "Unification.Signalling.Record": ("Unification.TimeFromReversibleWhole",),
}

# Kink lemmas of `Unification.Saturation` at pin 094c15cc. The stored graph does not
# contain that module, so a theorem body that names one is the use.
WHOLE_THEOREM_NAMES = {
    "Unification.Saturation": (
        "forcedLoad_eq_zero_of_le",
        "forcedLoad_eq_sub_of_ge",
        "forcedLoad_slope_above",
        "forcedLoad_hasDerivAt_lt",
        "forcedLoad_hasDerivAt_gt",
        "forcedLoad_not_differentiableAt",
    ),
}


def whole_named_uses(mods, sources, targets):
    """Local theorems that name a whole-module theorem absent from the stored graph."""
    targets = set(targets)
    pairs = []
    for name in sources:
        mod = mods.get(name)
        if mod is None:
            continue
        for target in mod.imports:
            if target not in targets:
                continue
            for short in WHOLE_THEOREM_NAMES.get(target, ()):
                full = f"{target}.{short}"
                for decl in token_in_theorem(mod, full):
                    pairs.append((decl.name, full, name, target))
    return pairs


def graph_uses(graph, mods, sources, targets):
    """Theorem and definition uses recorded when `whole` was checked out."""
    targets = set(targets)
    theorem_pairs = []
    definitions = []
    for edge in graph["edges"]:
        if edge["kind"] != "uses":
            continue
        if edge["source"] not in sources or edge["target"] not in targets:
            continue
        mod = mods.get(edge["source"])
        if mod is None:
            continue
        for used in edge.get("used_theorems") or []:
            for decl in token_in_theorem(mod, used):
                theorem_pairs.append((decl.name, used, edge["source"], edge["target"]))
        for used in edge.get("used") or []:
            if used in (edge.get("used_theorems") or []):
                continue
            definitions.append((used, edge["source"], edge["target"]))
    return theorem_pairs, definitions


def cited_modules(text: str) -> set[str]:
    found = set()
    for match in MODULE_PATH.finditer(text):
        found.add(path_to_module(match.group(1)))
    for match in MODULE_DOT.finditer(text):
        found.add(match.group(1))
    for match in re.finditer(r"(?:[A-Za-z0-9_.-]+/)+[A-Za-z0-9_]+\.lean", text):
        found.add(path_to_module(match.group(0)))
    return {name for name in found if keep_module(name)}


def bridge_witnesses(mods, higher, lower_stage):
    """A copy: the text says the mathematics was ported or not imported, and names a lower-stage module."""
    out = []
    for name in sorted(higher):
        mod = mods.get(name)
        if mod is None or not PORT.search(mod.raw):
            continue
        for cited in sorted(cited_modules(mod.raw)):
            if stage_of(cited) != lower_stage:
                continue
            if cited in mod.imports:
                continue
            # keep the cited name and one short cue from the file
            cue = "ported" if re.search(r"ported", mod.raw, re.I) else "not imported"
            out.append((name, cited, cue))
    return out


def reading_lines(mods, higher, keywords):
    keys = tuple(k.lower() for k in keywords)
    rows = []
    for name in sorted(higher):
        mod = mods.get(name)
        if mod is None:
            continue
        lines = mod.raw.splitlines()
        for i, line in enumerate(lines):
            if "THESIS" not in line:
                continue
            blob = " ".join(x.strip() for x in lines[i:i + 3])
            blob = re.sub(r"\s+", " ", blob).strip()
            low = blob.lower()
            if not any(k in low for k in keys):
                continue
            if "author's reading" not in low and "not proved" not in low and "reading" not in low:
                continue
            if any(w in low for w in FORBIDDEN):
                continue
            rows.append((name, blob[:280]))
    return rows


def reaches_whole(name, adj):
    seen = set()
    stack = [name]
    while stack:
        node = stack.pop()
        if node in seen:
            continue
        seen.add(node)
        if is_whole(node):
            return True
        stack.extend(adj.get(node, ()))
    return False


def gap_count(mods, adj):
    gaps = 0
    total = 0
    for name, mod in mods.items():
        if mod.upstream or not mod.decls or name.endswith("Audit"):
            continue
        total += 1
        if not reaches_whole(name, adj):
            gaps += 1
    return gaps, total


def fmt_path(path):
    if not path:
        return "none"
    return " → ".join(f"`{p}`" for p in path)


def joint_record(key_low, key_high, mods, adj, graph, index, closure, members):
    higher = members[key_high]
    lower = members[key_low]
    direct = []
    for src in sorted(higher):
        for target in sorted(adj.get(src, ())):
            if target in lower:
                direct.append((src, target))
    path = shortest(adj, higher, lower)
    local = local_uses(mods, index, closure, higher, lower & set(mods))
    theorem_pairs = sorted({
        (d.name, c.name, d.module, c.module)
        for d, c in local if d.kind == "theorem" and c.kind == "theorem"
    })
    def_pairs = sorted({
        (d.name, c.name, d.module, c.module)
        for d, c in local if not (d.kind == "theorem" and c.kind == "theorem")
    })
    g_th, g_def = graph_uses(graph, mods, higher, lower)
    for pair in g_th:
        if pair not in theorem_pairs:
            theorem_pairs.append(pair)
    for pair in whole_named_uses(mods, higher, lower):
        if pair not in theorem_pairs:
            theorem_pairs.append(pair)
    theorem_pairs = sorted(set(theorem_pairs))
    definitions = sorted(set(g_def))
    bridges = bridge_witnesses(mods, higher, key_low)
    if theorem_pairs:
        label = "PROVED"
    elif bridges:
        label = "BRIDGE"
    else:
        label = "THESIS"
    return {
        "low": key_low,
        "high": key_high,
        "label": label,
        "direct": direct,
        "path": path,
        "theorems": theorem_pairs,
        "local_other": def_pairs,
        "definitions": definitions,
        "bridges": bridges,
    }


def skips_to(adj, sources, targets):
    rows = []
    targets = set(targets)
    for src in sorted(sources):
        for target in sorted(adj.get(src, ())):
            if target in targets:
                rows.append((src, target))
    return rows


def render(repo: Path) -> str:
    mods = depgraph.load(repo)
    graph = load_graph(repo)
    nodes, adj = import_adj(mods)
    for node in nodes:
        stage_of(node)  # virtual whole modules are classified by name when cited or imported
    members = {key: set() for key, _ in STAGES}
    for name in nodes:
        key = stage_of(name)
        if key:
            members[key].add(name)
    # a cited module may not be an import target; bridge detection adds it when seen in text
    for mod in mods.values():
        if not PORT.search(mod.raw):
            continue
        for cited in cited_modules(mod.raw):
            key = stage_of(cited)
            if key:
                members[key].add(cited)
    index = decl_index(mods)
    closure = closure_of(mods)
    gaps, substantive = gap_count(mods, adj)
    stored = graph["stats"]["spine"]
    stored_n = len(graph["spine"]["modules"])
    titles = dict(STAGES)
    joints = []
    for (low, _), (high, _) in zip(STAGES, STAGES[1:]):
        joints.append(joint_record(low, high, mods, adj, graph, index, closure, members))

    # readings and skips are joint-specific and computed here
    readings = {
        "codes": reading_lines(mods, members["games"], ("code", "saturation")),
        "causal": reading_lines(mods, members["codes"], ("causal", "time", "reversible")),
    }
    code_to_measure = skips_to(adj, members["codes"], members["measure"])
    code_to_geometry = skips_to(adj, members["codes"], members["geometry"])
    causal_present = "Unification.CausalTime" in nodes or any(
        "Unification.CausalTime" in m.raw for m in mods.values()
    )
    # internal uses of the time module, inside the causal stage
    internal = []
    g_th, _ = graph_uses(graph, mods, members["causal"], members["causal"])
    for user, used, src, dst in g_th:
        if dst.startswith("Unification.Time") or "CausalTime" in dst:
            internal.append((user, used))
    internal = sorted(set(internal))

    out = []
    a = out.append
    a("# Spine map")
    a("")
    a("This is one connected library with labelled joints. It is not a single derivation "
      "from spatial dimension to law. Each step up adds structure that the level below does not fix.")
    a("")
    a("Generated by `tools/spine_map.py` from current `import` lines (`tools/depgraph.py` on `lean/`) "
      "and from theorem uses in `data/throughline/graph.json`. "
      "A joint is **PROVED** when a theorem in the upper stage uses a theorem in the lower stage. "
      "It is **BRIDGE** when the same mathematics is instantiated in both and the copy does not import the original. "
      "It is **THESIS** when neither holds.")
    a("")
    a(f"Substantive modules with no import path to `whole`: **{gaps}** of {substantive}. "
      "A substantive module has at least one declaration and is not the audit module. "
      "A path is a chain of imports reaching `Unification.*`, `Games.*`, `Whole.*`, "
      "`Speculative.*`, `NeuroImaging.*` or `Vendor.*`. "
      f"The stored graph records `{stored.get('gap', 0)}` such modules among the {stored_n} it counted.")
    a("")
    if causal_present:
        a("`Unification.CausalTime` is named in the tree.")
    else:
        a("`Unification.CausalTime` is not a node in the stored graph, and no file under `lean/` imports it. "
          "The time module the graph records is `Unification.TimeFromReversibleWhole`.")
    a("")
    counts = ", ".join(f"{titles[k]} ({len(members[k])})" for k, _ in STAGES)
    a("Stage sizes: " + counts + ".")
    a("")
    a("## Joints")
    a("")
    for joint in joints:
        low, high = joint["low"], joint["high"]
        a(f"### {titles[low]} → {titles[high]}")
        a("")
        a(f"**{joint['label']}.**")
        a("")
        if joint["direct"]:
            a("Imports from the upper stage into the lower:")
            a("")
            for src, target in joint["direct"]:
                a(f"- `{src}` imports `{target}`")
            a("")
        else:
            a("No direct import from the upper stage into the lower. "
              f"Shortest import path: {fmt_path(joint['path'])}.")
            a("")
        if joint["theorems"]:
            a("Theorem uses:")
            a("")
            grouped = defaultdict(list)
            for user, used, _src, _dst in joint["theorems"]:
                grouped[used].append(user.split(".")[-1])
            for used in sorted(grouped):
                users = ", ".join(f"`{u}`" for u in sorted(set(grouped[used])))
                a(f"- `{used}` ← {users}")
            a("")
        else:
            a("No theorem in the upper stage uses a theorem in the lower stage.")
            a("")
        defs = []
        for used, src, dst in joint["definitions"]:
            defs.append(f"`{src}` uses `{used}` (not a theorem) in `{dst}`")
        # local non-theorem uses, capped
        for user, used, _s, dst in joint["local_other"]:
            if used.split(".")[-1][:1].isupper() or "Faithful" in used or used.endswith("Readout"):
                defs.append(f"`{user}` uses `{used}` in `{dst}`")
        if defs and joint["label"] != "PROVED":
            seen = []
            for row in defs:
                if row not in seen:
                    seen.append(row)
            a("Other uses:")
            a("")
            for row in seen[:8]:
                a(f"- {row}")
            a("")
        if joint["bridges"]:
            a("Same mathematics, no import of the original:")
            a("")
            for src, cited, cue in joint["bridges"]:
                a(f"- `{src}` ({cue}) names `{cited}` and does not import it")
            a("")
        if high == "games" and low == "codes" and readings["codes"]:
            a("Readings in the upper stage:")
            a("")
            for name, text in readings["codes"][:4]:
                a(f"- `{name}`: {text}")
            a("")
        if high == "codes" and low == "causal":
            copies = bridge_witnesses(mods, members["codes"], "codes")
            if copies:
                a("Inside the upper stage, a copy that does not import its original:")
                a("")
                for src, cited, _cue in copies:
                    a(f"- `{src}` names `{cited}` and does not import it")
                a("")
            if readings["causal"]:
                a("Readings in the upper stage:")
                a("")
                for name, text in readings["causal"][:4]:
                    a(f"- `{name}`: {text}")
                a("")
            else:
                a("No comment in the upper stage marked as a reading names the time modules.")
                a("")
            if code_to_measure or code_to_geometry:
                a("Imports that skip this joint:")
                a("")
                for src, target in code_to_measure + code_to_geometry:
                    a(f"- `{src}` imports `{target}`")
                a("")
        if high == "causal" and internal:
            a("Inside the time stage (not a joint with measurement):")
            a("")
            for user, used in internal:
                a(f"- `{user}` uses `{used}`")
            a("")
    a("## Weakest joints")
    a("")
    a("THESIS-only joints, and stages with no import path into the stage below:")
    a("")
    for joint in joints:
        no_path = joint["path"] is None
        if joint["label"] == "THESIS" or no_path:
            path_bit = "no import path" if no_path else "an import path exists"
            a(f"- {titles[joint['low']]} → {titles[joint['high']]}: "
              f"**{joint['label']}**, {path_bit}")
    # non-PROVED joints, in chain order; the count is whatever `rest` holds
    proved = [j for j in joints if j["label"] == "PROVED"]
    rest = [j for j in joints if j["label"] != "PROVED"]
    a("")
    a("Strongest joints: " + "; ".join(
        f"{titles[j['low']]} → {titles[j['high']]} ({j['label']})" for j in proved
    ) + ".")
    a("")
    a("The non-PROVED joints, in chain order: " + "; ".join(
        f"{titles[j['low']]} → {titles[j['high']]} ({j['label']})" for j in rest
    ) + ".")
    a("")
    text = "\n".join(out)
    if not text.endswith("\n"):
        text += "\n"
    return text


def check(text: str, repo: Path) -> list[str]:
    errors = []
    for word in FORBIDDEN:
        if re.search(rf"\b{word}\b", text):
            errors.append(f"forbidden word: {word}")
    for needle in ("This is one connected library with labelled joints.",
                   "It is not a single derivation from spatial dimension to law.",
                   "Each step up adds structure that the level below does not fix.",
                   "Unification.CausalTime",
                   "## Weakest joints"):
        if needle not in text:
            errors.append(f"missing: {needle}")
    for label in ("**PROVED.**", "**BRIDGE.**", "**THESIS.**"):
        if label not in text:
            errors.append(f"missing label {label}")
    # gap figure must match a fresh count
    mods = depgraph.load(repo)
    _nodes, adj = import_adj(mods)
    gaps, _total = gap_count(mods, adj)
    if f"**{gaps}**" not in text:
        errors.append(f"gap count {gaps} not in text")
    return errors


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    repo = args.repo.resolve()
    text = render(repo)
    out = args.out or repo / "docs/SPINE_MAP.md"
    problems = check(text, repo)
    if args.check:
        on_disk = out.read_text(encoding="utf-8") if out.exists() else ""
        if on_disk != text:
            problems.append("docs/SPINE_MAP.md does not match a fresh render")
        if problems:
            for p in problems:
                print(p, file=sys.stderr)
            return 1
        print("ok")
        return 0
    if problems:
        for p in problems:
            print(p, file=sys.stderr)
        return 1
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    # one-line summary for the operator
    for line in text.splitlines():
        if line.startswith("The non-PROVED joints") or line.startswith("Substantive") or line.startswith("**"):
            print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
