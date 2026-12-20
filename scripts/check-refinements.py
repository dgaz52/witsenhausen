"""Check the refinement modules and audit named proofs declared in them."""
from pathlib import Path
import os
import re
import subprocess

modules = ["ProfileEnergy", "Retained", "SharedRisk", "TailEnvelope", "Posterior", "Transfer", "ReceiverIntegral", "BoundComparison"]
out = Path(".lake/build/lib/lean").resolve()
(out / "Witsenhausen").mkdir(parents=True, exist_ok=True)
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH", "")
targets = []
imports = []
for module in modules:
    rel = Path("Witsenhausen") / (module + ".lean")
    src = rel.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|native_decide|implemented_by)\b", src):
        raise SystemExit(f"Unapproved declaration or tactic in {rel}")
    namespaces = re.findall(r"(?m)^namespace (Witsenhausen\.\w+)", src)
    names = re.findall(r"(?m)^(?:theorem|lemma) ([\w']+)", src)
    if len(namespaces) != 1 or not names:
        raise SystemExit(f"Expected one namespace and named theorems in {rel}")
    imports.append("import Witsenhausen." + module)
    targets.extend(namespaces[0] + "." + n for n in names)
    print("Checking", rel, flush=True)
    subprocess.run(["lean", "-j2", "-o", out / rel.with_suffix(".olean"), rel], check=True)
audit = "\n".join(imports + ["import Lean"] + ["#print axioms " + n for n in targets])
audit += """
open Lean in
run_cmd do
  for n in #[NAMES] do
    for ax in ← Lean.collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
""".replace("NAMES", ", ".join("`" + n for n in targets))
subprocess.run(["lean", "-j2", "--stdin"], input=audit, text=True, encoding="utf-8", check=True)
print("Axiom check passed for", len(targets), "declarations.")
