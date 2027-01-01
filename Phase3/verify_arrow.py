"""Run in Phase3 to check the frozen inputs, the complete audit and kernel replay."""
from pathlib import Path
import hashlib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_files(root, manifest, expected):
    if digest(manifest) != expected:
        raise ValueError(f"Unexpected frozen manifest: {manifest}")
    lines = manifest.read_text().splitlines()
    for line in lines:
        value, name = line.split()
        if digest(root / name) != value:
            raise ValueError(f"Changed frozen file: {root / name}")
    print(expected, manifest, f"({len(lines)} files checked)")


def check_inputs():
    check_files(Path(".."), Path("../checks/phase1.sha256"),
                "efa988c5f5c57a76c3933d6c75c76c8ff7c0c5f06fc903de3a36f44ec6c6ce94")
    check_files(Path("../Phase2"), Path("../Phase2/target.sha256"),
                "e797d165ed2400df54c17e6116e0cb040c0a405fff5df892c4293a78b082fbb4")


def arrow_audit(names, entries):
    base = verify.audit_text(names, entries)
    selected = [
        "CurveScheme.RegularPart", "CurveScheme.ExactInertia", "CurveWeilBase.Model",
        "CurveQuotient.Presentation", "CurveGlobal.Generic", "CurveFibre.valuation",
        "Cartan.Based.Xmin.Numbered", "Cartan.Based.Xmin.Integral",
        "Cartan.Based.Xmin.value", "Cartan.Based.Xmin.integralDivisor",
        "Target.Centralizer", "Target.Centralizer.inducedByInner",
        "Target.Centralizer.Normalization", "Target.ByLabel", "Target.Character",
        "Target.unitTest", "Target.Dominates", "Target.Centralizer.neutral",
        "Target.Centralizer.Q", "Branch.psi", "Unramified.psi",
    ]
    definitions = [f"Liu1912.{name}" for name in selected]
    definitions.extend(name for name, kind in entries if kind in ("def", "abbrev", "structure"))
    start = base.index("#print Liu1912.")
    end = base.index("#check ", start)
    return base[:start] + "".join(f"#print {name}\n" for name in definitions) + "\n" + base[end:]


def main():
    check_inputs()
    names = verify.modules()
    sources = [Path(name + ".lean") for name in names]
    entries = [item for path in sources for item in verify.declarations(path)]
    expected = arrow_audit(names, entries)
    audit = Path("Audit.lean")
    if sys.argv[1:] == ["--write-audit"]:
        audit.write_text(expected)
        print(f"Generated {len(entries)} checks for {len(names)} modules.")
        return
    if sys.argv[1:] or audit.read_text() != expected:
        raise ValueError("Unexpected arguments or stale Phase 3 Audit.lean")
    files = [*sources, audit, Path("verify_arrow.py"), Path("lake-manifest.json"),
             Path("lakefile.toml"), Path("lean-toolchain")]
    manifest = "".join(f"{digest(path)}  {path}\n" for path in sorted(files))
    if Path("arrow.sha256").read_text() != manifest:
        raise ValueError("Phase 3 files differ from arrow.sha256")
    print(digest(Path("arrow.sha256")), "arrow.sha256")
    print(manifest, end="")
    verify.run("lean", "--version")
    verify.run("lake", "--wfail", "build", *names)
    log = verify.run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
    verify.check_log(log, names, entries)
    for name in names:
        replay = verify.run("lake", "env", "leanchecker", "--verbose", name)
        if replay.splitlines().count(f"replaying {name}") != 1:
            raise ValueError(f"No unique confirmation for {name}")
        print(name, "replayed successfully.")
    check_inputs()
    if any(digest(Path(name)) != value for value, name in
           (line.split() for line in manifest.splitlines())):
        raise ValueError("Phase 3 source changed during verification")
    print(f"Verified all {len(names)} Phase 3 modules.")


if __name__ == "__main__":
    main()
