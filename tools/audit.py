#!/usr/bin/env python3
"""Inspect source declarations and check against the imported Lean environment."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# Keep the historical order and append the eight family modules.
BASE_ORDER = tuple((ROOT / 'evidence/modules.txt').read_text(encoding="utf-8").splitlines())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def upstream(mathlib):
    manifest = ROOT / "upstream/mathlib-manifest.json"
    table = ROOT / "upstream/upstream-sources.tsv"
    require(hashlib.sha256(manifest.read_bytes()).hexdigest() ==
            "9b9a15f25da3271e750132480ff2d3e7edcee3570b13cb7ef60e907bb5e55527",
            "Unexpected upstream manifest")
    require(hashlib.sha256(table.read_bytes()).hexdigest() ==
            "2ae677800918e74c2f48d63a14195a768816f08f914246541d7e1af2214f9859",
            "Unexpected upstream source table")
    require(manifest.read_bytes() == (mathlib / "lake-manifest.json").read_bytes(),
            "Mathlib manifest mismatch")
    with table.open(encoding="utf-8") as f:
        sources = list(csv.DictReader(f, delimiter="\t"))
    for row in sources:
        package = row["package"]
        base = mathlib if package == "mathlib" else mathlib / ".lake/packages" / package
        path = base / row["file"]
        require(hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"],
                f"Source mismatch: {path}")
    print("Upstream source hashes verified:", len(sources))


def source_lines(path):
    """Skip nested block comments and line comments, preserving line numbers."""
    depth = 0
    for i, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        text = ""
        while raw:
            pos = re.search(r"/-|-/" if depth else r"/-|--", raw)
            if not depth:
                text += raw[:pos.start()] if pos else raw
            if not pos or pos.group() == "--":
                break
            depth += 1 if pos.group() == "/-" else -1
            raw = raw[pos.end():]
            text += " "
        if text.strip():
            yield i, text.strip()
    require(not depth, f"Unclosed comment in {path}")


def module_dependencies(folder):
    """Read the local import graph of the flat project modules in lean/."""
    sources = {p.stem: p for p in folder.glob("*.lean") if p.is_file()}
    require(sources, f"No Lean sources in {folder}")
    deps = {m: set() for m in sources}
    for m, path in sources.items():
        require(re.fullmatch(r"[A-Za-z_]\w*", m), f"Unexpected module name: {m}")
        for line, text in source_lines(path):
            imp = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(.+)", text)
            if imp:
                for imported in imp[1].split():
                    require(re.fullmatch(r"[\w.']+", imported),
                            f"Unparsed import at {m}.lean:{line}")
                    if imported in sources:
                        deps[m].add(imported)
                    else:
                        require(imported.startswith("Mathlib."), f"Unresolved import {imported} from {m}")
    return deps


def module_order(folder):
    """Stable topological order of the local import graph."""
    deps = module_dependencies(folder)
    priority = {m: i for i, m in enumerate(BASE_ORDER)}
    order = []
    while deps:
        ready = [m for m, parents in deps.items() if not parents]
        if not ready:
            blocked = ", ".join(f"{m} <- {sorted(deps[m])}" for m in sorted(deps))
            raise SystemExit(f"Local import cycle: {blocked}")
        m = min(ready, key=lambda name: (priority.get(name, len(priority)), name))
        order.append(m)
        del deps[m]
        for parents in deps.values():
            parents.discard(m)
    return tuple(order)


MODULES = module_order(ROOT / "lean")
require(MODULES == BASE_ORDER and len(MODULES) == 1020, "Check project files and topological order")


def ready_pairs(folder):
    """Group adjacent modules only when both have all predecessors in earlier groups.

    Flattening the groups reproduces the serial module order, so the same
    modules.txt and declaration index work with one or two workers.
    """
    deps = module_dependencies(folder)
    done = set()
    i = 0
    while i < len(MODULES):
        m = MODULES[i]
        require(deps[m] <= done, f"Missing predecessors for {m}")
        i += 1
        pair = [m]
        if i < len(MODULES) and deps[MODULES[i]] <= done:
            pair.append(MODULES[i])
            i += 1
        yield pair
        done.update(pair)
    require(done == set(deps), "Module set changed during scheduling")


def declarations(folder):
    """Source layout of this package. Sections are scoped but do not add name components."""
    result = {}
    for mod in MODULES:
        stack = []
        start = len(result)
        for i, s in source_lines(folder / (mod + ".lean")):
            loc = f"{mod}.lean:{i}"
            require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide)\b", s),
                    f"Forbidden term at {loc}")
            scope = re.fullmatch(r"(?:(?:public|noncomputable)\s+)*(namespace|section|end)"
                                 r"(?:\s+([\w.']+))?", s)
            if scope:
                kind, label = scope.groups()
                if kind == "end":
                    for part in reversed(label.split(".") if label else [None]):
                        require(stack and (part is None or part == stack[-1][1]), f"Bad end at {loc}")
                        stack.pop()
                elif kind == "namespace":
                    require(label, f"Unnamed namespace at {loc}")
                    stack.extend((kind, part) for part in label.split("."))
                else:
                    stack.append((kind, label))
                continue
            # Attributes, visibility modifiers, and optionally qualified theorem names.
            decl = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(private|protected|public)\s+)?"
                            r"(?:theorem|lemma)\s+([\w.']+)(?=\s|:|$)", s)
            if decl:
                prefix = [x for kind, x in stack if kind == "namespace"]
                name = (decl[2].removeprefix("_root_.") if decl[2].startswith("_root_.")
                        else ".".join(prefix + [decl[2]]))
                require(name not in result, f"Duplicate theorem {name}")
                result[name] = (mod, i, decl[1] == "private")
            else:
                require(not re.search(r"\b(?:theorem|lemma)\b", s), f"Unparsed declaration at {loc}")
        require(not stack and len(result) > start, f"Unexpected module layout in {mod}")
    return result


# Verify every project declaration, including generated ones. Private names are
# resolved in Lean so the script need not guess their internal numeric suffixes.
INVENTORY = r"""
import Lean.Util.CollectAxioms
open Lean
set_option format.width 4096
set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let mods : List String := MODULE_LIST
  let priv : List String := PRIVATE_LIST
  let mut rs : Array Json := #[]
  for (n,ci) in e.constants do
    let some i := e.getModuleIdxFor? n | continue
    let m := e.header.moduleNames[i.toNat]!.toString
    unless mods.contains m do continue
    if ci.isAxiom then throwError "Project axiom {n}"
    let ax ← collectAxioms n
    unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom in {n} {ax}"
    let user := (privateToUserName n).toString
    if priv.contains user then
      let id := mkIdent n
      Lean.Elab.Command.elabCommand (← `(command| #print axioms $id:ident))
    rs := rs.push (Json.mkObj [("module",toJson m), ("name",toJson n.toString),
      ("user",toJson user), ("theorem",toJson ci.isTheorem),
      ("axioms",toJson (ax.map fun a => a.toString))])
  IO.FS.writeFile "inventory.json" (Json.arr rs).compress
"""


def check():
    # The caller provides a fresh directory containing the replayed modules.
    names = declarations(Path.cwd())
    priv = [n for n, (_, _, p) in names.items() if p]
    code = "".join(f"import {m}\n" for m in MODULES)
    code += INVENTORY.replace("MODULE_LIST", json.dumps(MODULES)).replace(
        "PRIVATE_LIST", json.dumps(priv, ensure_ascii=False))
    code += "".join(f"#print axioms {n}\n" for n in names if n not in priv)
    Path("Audit.lean").write_text(code, encoding="utf-8")
    proc = subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    Path("audit.txt").write_text(proc.stdout, encoding="utf-8")
    print(proc.stdout, end="")
    require(proc.returncode == 0, "Lean declaration audit failed")
    printed = {}
    # Lean may wrap a long private module prefix plus its axiom list.
    for line in re.sub(r",\n[ \t]+", ", ", proc.stdout).splitlines():
        rec = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(rec and rec[1] not in printed, f"Unexpected Lean output: {line}")
        axioms = set(rec[2].split(", ")) if rec[2] else set()
        require(axioms <= ALLOWED, f"Forbidden axioms: {line}")
        printed[rec[1]] = axioms
    records = json.loads(Path("inventory.json").read_text(encoding="utf-8"))
    found = {}
    for row in records:
        name = row["user"]
        if name not in names:
            continue
        require(name not in found and row["theorem"] and row["module"] == names[name][0],
                f"Wrong declaration or module for {name}")
        require(printed.get(row["name"]) == set(row["axioms"]), f"Axiom record mismatch: {name}")
        found[name] = row
    require(set(found) == set(names) and len(printed) == len(names), "Incomplete theorem audit")
    with Path("theorems.tsv").open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(["module", "line", "name", "private", "axioms"])
        for n, (m, i, p) in names.items():
            out.writerow([m, i, n, int(p), ", ".join(sorted(found[n]["axioms"]))])
    print(f"OK. {len(records)} project declarations checked. "
          f"{len(names)} source theorems ({len(priv)} private) matched to #print axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("modules", help="Show the replay order")
    commands.add_parser("pairs", help="Group the replay order into one or two independent modules per line")
    commands.add_parser("upstream", help="Check mathlib and package sources").add_argument("mathlib", type=Path)
    commands.add_parser("list", help="Show source theorem locations and names")
    commands.add_parser("check", help="Audit the compiled modules in the current replay directory")
    args = parser.parse_args()
    if args.action == "modules":
        print(*MODULES, sep="\n")
    elif args.action == "pairs":
        for pair in ready_pairs(ROOT / "lean"):
            print(*pair)
    elif args.action == "upstream":
        upstream(args.mathlib)
    elif args.action == "list":
        for n, (m, i, p) in declarations(ROOT / "lean").items():
            print(f"{m}.lean:{i}\t{n}" + ("\tprivate" if p else ""))
    else:
        check()
