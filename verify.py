#!/usr/bin/env python3
"""Check a source distribution and the archived evidence. No Lean installation required."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from collections import Counter, deque

sys.dont_write_bytecode = True
from tools import audit

ROOT = Path(__file__).resolve().parent
E = ROOT / "evidence"
LOG = E / "logs"
require = audit.require


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def rows(p):
    with p.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def load(p):
    return json.loads(p.read_text(encoding="utf-8"))


def check_files():
    files = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        value, sep, rel = line.partition("  ")
        p = ROOT / rel
        require(sep and rel not in files and not Path(rel).is_absolute()
                and ".." not in Path(rel).parts and p.resolve().is_relative_to(ROOT)
                and p.is_file() and not p.is_symlink() and digest(p) == value,
                "Missing, unsafe or altered file: " + rel)
        files.add(rel)
    included = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
                if p.is_file() and p.relative_to(ROOT).parts[0] != ".git"
                and "__pycache__" not in p.parts and p.name != ".DS_Store"}
    require(files | {"SHA256SUMS"} == included, "Check the distribution for extra files")
    require(len(audit.MODULES) == 1020, "Incomplete module list")
    pinned = rows(E / "sources.tsv")
    for i, r in enumerate(pinned):
        require(int(r["batch"]) == (34 if i < 1012 else i - 964), "Unexpected source batch")
        require(digest(ROOT / "lean" / r["file"]) == r["sha256"], r["file"])
    require(len(pinned) == len({r["file"] for r in pinned}) == 1020
            and {r["file"] for r in pinned} == {f"{m}.lean" for m in audit.MODULES},
            "Incomplete source table")
    external = set()
    for p in [*sorted((ROOT / "lean").glob("*.lean")), *sorted((ROOT / "checks").glob("*.lean"))]:
        for _, s in audit.source_lines(p):
            if s.startswith("import "):
                for mod in s.split()[1:]:
                    if mod.startswith("Mathlib."):
                        external.add(mod)
                    else:
                        require(mod in audit.MODULES, "Unresolved import " + mod)
    require(len(external) == 52, "Unexpected direct mathlib imports")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Toolchain mismatch")
    deps = ROOT / "upstream"
    packages = rows(deps / "upstream.tsv")
    revs = {p["name"]: p["rev"] for p in load(deps / "mathlib-manifest.json")["packages"]}
    revs["mathlib"] = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
    require(len(packages) == 9 and revs == {p["package"]:p["revision"] for p in packages},
            "Incorrect dependency revisions")
    sources = rows(deps / "upstream-sources.tsv")
    require(Counter(r["package"] for r in sources) ==
            {p["package"]: int(p["lean_files"]) for p in packages}, "Source counts")
    keys = {(r["package"], r["file"]) for r in sources}
    require(len(sources) == len(keys) == 10187, "Incomplete upstream source list")
    require(all(("mathlib", m.replace(".", "/") + ".lean") in keys for m in external),
            "Direct import absent from pinned upstream sources")
    print(f"{len(files)} file digests, 1020 ordered proof modules and 52 direct mathlib imports checked.")


def inventory(path):
    entries = load(path)
    out = {}
    for r in entries:
        n, deps = r["name"], r["axioms"]
        require(n not in out and set(deps) <= audit.ALLOWED and len(deps) == len(set(deps))
                and r["module"] in audit.MODULES and type(r["theorem"]) is bool, "Invalid entry " + n)
        out[n] = (r["module"], r["theorem"], sorted(deps))
    require(len(out) == 11538 and sum(r[1] for r in out.values()) == 9288, "Declaration totals")
    return out


def printed_axioms(p):
    printed = {}
    text = re.sub(r",\n[ \t]+", ", ", p.read_text(encoding="utf-8"))
    for line in text.splitlines():
        rec = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(rec and rec[1] not in printed, "Unexpected axiom log line " + line)
        printed[rec[1]] = sorted(rec[2].split(", ")) if rec[2] else []
    return printed


def check_evidence(inv):
    check = (LOG / "replay34.log").read_text(encoding="utf-8").splitlines()
    for token in ("Compiling ", "replaying "):
        require([s[len(token):] for s in check if s.startswith(token)] == list(audit.MODULES[:1012]),
                "Module sequence differs in " + token)
    require("Kernel replay passed for 1012 modules." in check, "Historical summary")
    for p in (ROOT / "checks").glob("Check*.lean"):
        require(p.stem + " type checks and examples passed." in check, p.name)
    printed = printed_axioms(LOG / "axioms34.txt")
    for batch, m in enumerate(audit.MODULES[1012:], 48):
        log = (LOG / f"lean{batch}.txt").read_text(encoding="utf-8").splitlines()
        value = digest(ROOT / "lean" / (m + ".lean"))
        require(f"replaying {m}" in log and f"sha256 {m}.lean {value}" in log
                and log[-1].startswith("PASS modules=1 "), "Replay evidence for " + m)
        client = ROOT / "checks" / f"Examples{batch}.lean"
        msg = (LOG / f"examples{batch}.txt").read_text(encoding="utf-8")
        require(f"sha256 {client.name} {digest(client)}" in msg and "PASS " in msg, client.name)
        part = printed_axioms(LOG / f"axioms{batch}.txt")
        require(part == {n: a for n, (mod, t, a) in inv.items() if mod == m and t},
                "Incremental axiom log " + m)
        require(not printed.keys() & part.keys(), "Duplicate axiom entry")
        printed.update(part)
    require(len(list((ROOT / "checks").glob("*.lean"))) == 41, "Client files")
    declarations = audit.declarations(ROOT / "lean")
    thms = rows(E / "theorems.tsv")
    internal = {r["user"]:r["name"] for r in load(E / "inventory.json") if r["theorem"]}
    require(len(declarations) == len(thms) == len({r["name"] for r in thms}) == 5605, "Theorem totals")
    for r in thms:
        n = r["name"]
        mod, line, private = declarations[n]
        require((mod, line, int(private)) == (r["module"], int(r["line"]), int(r["private"])), n)
        name = internal[n]
        deps = r["axioms"].split(", ") if r["axioms"] else []
        require(inv[name] == (mod, True, deps) and printed.get(name) == deps, "Axioms for " + n)
    links = rows(ROOT / "CONCORDANCE.tsv")
    require(len(links) == 260 and len({r["row"] for r in links}) == 120
            and len({r["lean_declaration"] for r in links}) == 210, "Concordance totals")
    for r in links:
        mod, line, _ = declarations[r["lean_declaration"]]
        require(r["source"] == f"lean/{mod}.lean" and int(r["line"]) == line, "Locator " + r["row"])
    print("Archived replay records, 11538 declarations, 5605 source theorems and 260 locators checked.")


def graph(inv):
    g = load(E / "references.json")
    require([r[0] for r in g] == sorted(inv), "Reference graph names")
    for row in g:
        require(len(row) == 4 and all(v == sorted(set(v)) and
                all(type(i) is int and 0 <= i < len(g) for i in v) for v in row[1:]),
                "Invalid reference row " + row[0])
    return g


def trace(g, start, goal):
    index = {row[0]: i for i, row in enumerate(g)}
    def resolve(n):
        key = n if n in index else "IsingStability.Stopped." + n
        require(key in index, "Unknown full or relative name " + n)
        return index[key]
    first, end = resolve(start), resolve(goal)
    q, prev = deque([first]), {first:None}
    while q and end not in prev:
        i = q.popleft()
        for label, neighbors in zip(("type", "body", "structural"), g[i][1:]):
            for j in neighbors:
                if j not in prev:
                    prev[j] = (i, label)
                    q.append(j)
    require(end in prev, "No project reference path")
    path = []
    while end != first:
        parent, label = prev[end]
        path.append(f"  {label} -> {g[end][0]}")
        end = parent
    print(g[first][0], *reversed(path), sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument("--compare", type=Path, help="compare fresh compiler outputs with the evidence")
    opts.add_argument("--trace", nargs=2, metavar=("FROM", "TO"), help="a shortest project reference path")
    args = parser.parse_args()
    check_files()
    inv = inventory(E / "inventory.json")
    check_evidence(inv)
    g = graph(inv)
    print("Saved evidence verified offline. This step does not invoke Lean.")
    if args.trace:
        trace(g, *args.trace)
    if args.compare:
        p = args.compare
        require(inv == inventory(p / "inventory.json"), "Fresh declaration inventory mismatch")
        require(rows(E / "theorems.tsv") == rows(p / "theorems.tsv"), "Fresh theorem table mismatch")
        require(g == load(p / "direct.json") == load(p / "references.json"), "Fresh reference graph mismatch")
        print("Both fresh graphs, the declaration inventory and source theorem table match.")


if __name__ == "__main__":
    main()
