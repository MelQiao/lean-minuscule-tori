"""Run from the Lean project directory. Requires the pinned toolchain and Mathlib cache."""
from pathlib import Path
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


def declarations(path):
    namespace = []
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            namespace.append(line.split()[1])
        if line.startswith("end "):
            namespace.pop()
        match = re.match(r"(?:@\[simp\] )?theorem (\S+)", line)
        if match:
            yield ".".join(namespace + [match[1]])


def main():
    modules = ["Solution", "Instances", "Divisors", "Ramification", "Laurent", "FixedField", "Frames", "Surjection", "Descent", "LocalPoints", "Unramified"]
    paths = [Path(m + ".lean") for m in modules]
    for name in [*paths, Path("Audit.lean"), Path("check_root_data.py"), Path("make_tables.py"),
                 Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json")]:
        print(hashlib.sha256(name.read_bytes()).hexdigest(), name)
    run("lean", "--version")
    tables = subprocess.check_output([sys.executable, "-B", "make_tables.py"], text=True)
    if not tables.strip() or tables not in paths[1].read_text():
        raise ValueError("Generated table block differs from Instances.lean")
    print("Generated table block matches.")
    run(sys.executable, "-B", "check_root_data.py")
    run("lake", "--wfail", "build", *modules)
    log = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    expected = {name for p in paths for name in declarations(p)}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audit = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)
    checked = set(re.findall(r"^#check (\S+)", Path("Audit.lean").read_text(), re.M))
    if not expected or checked != expected or {name for name, _ in audit} != expected:
        raise ValueError("Incomplete declaration or axiom audit")
    for name, axioms in audit:
        if not set(axioms.split(", ")) <= allowed:
            raise ValueError((name, axioms))
    print(f"{len(expected)} named theorems checked. All axiom lists within allowlist.")
    for module in modules:
        run("lake", "env", "leanchecker", module)
        print(module, "replayed successfully.")


if __name__ == "__main__":
    main()
