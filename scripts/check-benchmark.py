"""Compile each local module once, in import order, on GitHub Actions."""
from pathlib import Path
from graphlib import TopologicalSorter
import os
import re
import subprocess
import sys

src = Path("Witsenhausen")
out = Path(".lake/build/lib/lean")
knots = [f"{i:02}" for i in range(41)]
groups = {k: [] for k in ["common", *knots, "final"]}
imports = {}
sources = {}
for path in [Path("Solution.lean"), *sorted(src.glob("*.lean"))]:
    name = path.stem
    sources[name] = path
    match = re.fullmatch(r"(?:GridFrames|RowDone|ClosedKnot)(\d\d)(?:[A-J]|J\d+)?", name)
    group = match[1] if match else "final" if name == "SharpBenchmark" else "common"
    groups[group].append(name)
    imports[name] = re.findall(
        rb"(?m)^[ \t]*(?:public +)?import +(?:all +)?(?:Witsenhausen\.(\w+)|(Solution)\b)", path.read_bytes())
    imports[name] = [(local or root).decode() for local, root in imports[name]]
for k in knots:
    required = {f"ClosedKnot{k}", *(f"RowDone{k}J{i}" for i in range(18)),
                *(f"GridFrames{k}{letter}" for letter in "ABCDEFGHIJ")}
    if set(groups[k]) != required:
        raise ValueError((k, required.symmetric_difference(groups[k])))
if groups["final"] != ["SharpBenchmark"] or not all(
        f"ClosedKnot{k}" in imports["SharpBenchmark"] for k in knots):
    raise ValueError("Incomplete benchmark")
order = list(TopologicalSorter(imports).static_order())
owners = {n: g for g, names in groups.items() for n in names}
for n in order:
    for dep in imports[n]:
        if owners[n] != "final" and owners[dep] not in ("common", owners[n]):
            raise ValueError((n, dep))
print(len(order), "modules,", len(groups["common"]), "shared,", len(knots), "knots", flush=True)
stage = sys.argv[1]
if stage == "--plan":
    sys.exit(0)
selected = set(groups[stage])
os.environ["LEAN_PATH"] = str(out.resolve()) + os.pathsep + os.environ.get("LEAN_PATH", "")
(out / src).mkdir(parents=True, exist_ok=True)
def obj(name):
    return out / sources[name].with_suffix(".olean")

for n in order:
    if n not in selected:
        continue
    for dep in imports[n]:
        if not obj(dep).is_file():
            raise FileNotFoundError(obj(dep))
    print("Checking", n, flush=True)
    subprocess.run(["lean", "-j2", "-o", obj(n), sources[n]], check=True)
    if not obj(n).is_file():
        raise FileNotFoundError(obj(n))
if stage == "final":
    subprocess.run(["lean", "-j2", "--stdin"], input="""
import Witsenhausen.SharpBenchmark
import Lean
#print axioms Witsenhausen.benchmark_sharp_lower
#print axioms Witsenhausen.sharp_benchmark
open Lean in
run_cmd do
  for n in #[`Witsenhausen.benchmark_sharp_lower, `Witsenhausen.sharp_benchmark] do
    for ax in ← Lean.collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
""", text=True, check=True)
else:
    for n in sorted(selected):
        module = obj(n)
        target = Path("artifacts") / module.parent.relative_to(out)
        target.mkdir(parents=True, exist_ok=True)
        for p in module.parent.glob(module.stem + ".*"):
            p.rename(target / p.name)
