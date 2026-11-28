"""Concatenate the development files AsoTuran/*.lean into a self-contained Solution.lean.

The definition of `aso` and the two theorem statements are copied verbatim from Challenge.lean."""
import os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORDER = ["Interval", "Psi", "Exchange", "ExchangeMain", "RealFacts", "Graph", "Multi", "Parts", "Main"]

challenge = open(os.path.join(ROOT, "Challenge.lean")).read()
# the aso definition block: from "open Classical in\n/-- The augmented" to the blank line after it
m = re.search(r"open Classical in\n/-- The augmented Sombor index.*?\n\n", challenge, re.S)
aso_def = m.group(0)
# the two theorem statements (without proofs)
thms = re.findall(r"((?:open Classical in\n)?/-- \*\*Xu–Das–Bera.*?:= by\n  sorry\n|/-- Conjecture 4\.1 for connected.*?:= by\n  sorry\n)", challenge, re.S)
assert len(thms) == 2, thms

out = ["module", "", "public import Mathlib", "",
       "/-!", "# Solution: Xu–Das–Bera Conjecture 4.1 (ASO is maximised by the Turán graph)", "",
       "Self-contained proof, assembled from the development files `AsoTuran/*.lean` (concatenated in import",
       "order). See `README.md` for the structure of the proof.", "-/", "",
       "@[expose] public section", "",
       "set_option linter.unusedVariables false", "set_option linter.unusedSimpArgs false",
       "set_option linter.unusedSectionVars false", "set_option linter.style.longLine false", "",
       "namespace AsoTuran", "", "open SimpleGraph", "", aso_def.rstrip(), "", "end AsoTuran", ""]
for name in ORDER:
    src = open(os.path.join(ROOT, "AsoTuran", name + ".lean")).read()
    src = "\n".join(l for l in src.splitlines() if not l.startswith("import "))
    out.append(f"-- ===== AsoTuran/{name}.lean =====")
    out.append(src.strip())
    if re.search(r"^noncomputable section\s*$", src, re.M):
        out.append("\nend")
    out.append("")

proofs = ["main k G hn hk hP₂", "main k G hn hk (connected_noP2 G hn hc)"]
out += ["-- ===== The two Challenge theorems =====", "", "namespace AsoTuran", "", "open SimpleGraph", ""]
for t, p in zip(thms, proofs):
    out.append(t.replace(":= by\n  sorry\n", ":=\n  " + p + "\n"))
out += ["end AsoTuran", "", "end", ""]
open(os.path.join(ROOT, "Solution.lean"), "w").write("\n".join(out))
print("wrote Solution.lean")
