"""Run from the Lean project directory. Requires the pinned toolchain and Mathlib cache."""
from collections import Counter
from pathlib import Path
import ast
import hashlib
import re
import subprocess
import sys


def run(*cmd):
    print("$", *cmd, flush=True)
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def modules():
    lake = Path("lakefile.toml").read_text()
    names = ast.literal_eval(re.search(r"^defaultTargets = (.*)$", lake, re.M)[1])
    libraries = re.findall(r'^\[\[lean_lib\]\]\nname = "(\w+)"$', lake, re.M)
    sources = {p.stem for p in Path(".").glob("*.lean")} - {"Audit"}
    if names != libraries or len(names) != len(sources) or set(names) != sources:
        raise ValueError("Lake targets, libraries and project sources disagree")
    return names


def declarations(path):
    """Collect source declarations using the project's heading style."""
    namespace = []
    code = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", code):
        raise ValueError(f"Prohibited declaration or proof shortcut in {path}")
    for line in code.splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        if line.startswith("end "):
            if namespace.pop() != line.split()[1]:
                raise ValueError(f"Unmatched namespace in {path}: {line}")
        match = re.match(
            r"^(?:@\[[^]]+\] )?(?:(?:local|noncomputable) )?"
            r"(theorem|lemma|def|abbrev|structure|inductive|instance) "
            r"(?:\(priority := \d+\) )?(\S+)", line)
        if match:
            kind, name = match.groups()
            if name == ":":
                if path.stem != "CurveQuotientGlue" or kind != "instance":
                    raise ValueError(f"Unrecognized anonymous declaration in {path}")
                name = "instIsLocallyDirectedI₀SchemeDirectedCoverCompFunctorGlueDataForget"
            yield ".".join([*namespace, name]), kind
    if namespace:
        raise ValueError(f"Open namespace in {path}")


def audit_text(names, entries):
    lines = ["module", "", "import Lean", *("import all " + name for name in names), ""]
    lines.extend(["/-! Selected definitions for human review. -/", """#print Liu1912.Table.conclusion
#print Liu1912.Data.relPrime
#print Liu1912.Data.rel
#print Liu1912.degree
#print Liu1912.Fibres
#print Liu1912.Fibres.Result
#print Liu1912.Fibres.localSum
#print Liu1912.Fibres.differences
#print Liu1912.Disc
#print Liu1912.Branch
#print Liu1912.Branch.orbit
#print Liu1912.Branch.push
#print Liu1912.Branch.characters
#print Liu1912.Branch.act
#print Liu1912.Branch.torus
#print Liu1912.Branch.orders
#print Liu1912.Branch.Q
#print Liu1912.Branch.reduce
#print Liu1912.Branch.product
#print Liu1912.Branch.param
#print Liu1912.Branch.psi
#print Liu1912.Branch.pullOrder
#print Liu1912.Quadratic.twist
#print Liu1912.Quadratic.disc
#print Liu1912.Frame
#print Liu1912.Frame.project
#print Liu1912.Frame.sectionMap
#print Liu1912.Quadratic.K
#print Liu1912.Quadratic.Chart
#print Liu1912.Quadratic.Chart.rational
#print Liu1912.AffineTorus
#print Liu1912.AffineTorus.integral
#print Liu1912.Source
#print Liu1912.Transfer
#print Liu1912.Transfer.Induces
#print Liu1912.Transfer.Result
#print Liu1912.Unramified.psi
#print Liu1912.CurveScheme.RegularPart
#print Liu1912.Table.LocalData
#print Liu1912.Table.Checked
#print Liu1912.Table.IsReflection
#print Liu1912.Cartan.Based.Xmin.Numbered
#print Liu1912.Cartan.Based.Xmin.Integral
#print Liu1912.Cartan.Based.Xmin.labelAction
#print Liu1912.CurveScheme.ExactInertia
#print Liu1912.CurveScheme.SourceComparison
#print Liu1912.CurveScheme.FixedBase.ForParameter
#print Liu1912.CurveScheme.FixedBase.OrdinaryWeil
#print Liu1912.CurveScheme.FixedBase.RamifiedWeil
#print Liu1912.CurveScheme.SignedComparison
#print Liu1912.CurveScheme.ChangeUnit
#print Liu1912.CurveQuotient.pullAt
#print Liu1912.CurveQuotient.Ordinary
#print Liu1912.CurveWeilBase.Model
#print Liu1912.CurveScheme.BranchChart
#print Liu1912.CurveQuotient.TwoMaps
#print Liu1912.CurveQuotient.Reflected
#print Liu1912.CurveQuotient.Presentation
#print Liu1912.CurveGlobal.Generic
#print Liu1912.CurveFibre.valuation
#print Liu1912.CurveFibre.regularUnits
#print Liu1912.Weil""", ""])
    for name, _ in entries:
        lines.extend([f"#check {name}", f"#print axioms {name}", ""])
    # Check generated constants as well as the declarations named in source.
    lines.append("""open Lean in
set_option maxHeartbeats 12000000 in
run_cmd
  let env ← getEnv
  let mods : Array Name := #[MODULE_LIST]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "Module not imported: {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No constants: {m}"
    for n in names do
      let ax ← collectAxioms n
      for a in ax do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n}"
    logInfo m!"AuditModule {m} {names.size}"
""".replace("MODULE_LIST", ", ".join("`" + m for m in names)))
    return "\n".join(lines) + "\n"


def check_log(log, names, entries):
    expected = Counter(name for name, _ in entries)
    if not expected or any(n != 1 for n in expected.values()):
        raise ValueError("Empty or duplicate declaration list")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audit = re.findall(r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                       r"does not depend on any axioms)", log, re.M)
    actual = Counter(name for name, _ in audit)
    if actual != expected:
        raise ValueError(("Incomplete axiom audit", expected - actual, actual - expected))
    for name, axioms in audit:
        if axioms and not {a.strip() for a in axioms.split(",")} <= allowed:
            raise ValueError((name, axioms))
    counts = re.findall(r"^AuditModule (\w+) (\d+)$", log, re.M)
    if [name for name, _ in counts] != names or any(int(n) <= 0 for _, n in counts):
        raise ValueError("Incomplete module audit")
    print(Counter(kind for _, kind in entries))
    print(f"{len(entries)} explicit declarations checked. "
          f"{sum(int(n) for _, n in counts)} kernel constants audited with generated declarations.")


def main():
    names = modules()
    paths = [Path(m + ".lean") for m in names]
    entries = [item for path in paths for item in declarations(path)]
    expected = audit_text(names, entries)
    if sys.argv[1:] == ["--write-audit"]:
        Path("Audit.lean").write_text(expected)
        print(f"Wrote {len(entries)} checks for {len(names)} modules.")
        return
    if sys.argv[1:] or Path("Audit.lean").read_text() != expected:
        raise ValueError("Unexpected arguments or stale Audit.lean. Regenerate with --write-audit.")
    for name in [*paths, Path("Audit.lean"), Path("verify.py"), Path("check_root_data.py"), Path("make_tables.py"),
                 Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json")]:
        print(hashlib.sha256(name.read_bytes()).hexdigest(), name)
    run("lean", "--version")
    tables = subprocess.check_output([sys.executable, "-B", "make_tables.py"], text=True)
    if not tables.strip() or tables not in Path("Instances.lean").read_text():
        raise ValueError("Generated table block differs from Instances.lean")
    print("Generated table block matches.")
    run(sys.executable, "-B", "check_root_data.py")
    run("lake", "--wfail", "build", *names)
    log = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    check_log(log, names, entries)
    for module in names:
        result = run("lake", "env", "leanchecker", "--verbose", module)
        if f"replaying {module}" not in result.splitlines():
            raise ValueError(f"No replay confirmation for {module}")
        print(module, "replayed successfully.")
    print(f"Verified all {len(names)} modules.")


if __name__ == "__main__":
    main()
