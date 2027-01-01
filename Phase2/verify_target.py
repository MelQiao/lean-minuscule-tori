"""From Phase2/, verify the pinned source and audit and replay every target module."""
from pathlib import Path
import hashlib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_source():
    manifest = Path("../checks/phase1.sha256")
    expected = "efa988c5f5c57a76c3933d6c75c76c8ff7c0c5f06fc903de3a36f44ec6c6ce94"
    if digest(manifest) != expected:
        raise ValueError("Not the frozen Phase 1 manifest")
    for line in manifest.read_text().splitlines():
        value, file = line.split()
        if digest(manifest.parent.parent / file) != value:
            raise ValueError(f"Phase 1 file changed: {file}")
    print(expected, manifest)


def target_audit(names, entries):
    # Reuse the root project's import list, exhaustive checks and kernel audit.
    base = verify.audit_text(names, entries)
    selected = [
        "Target.Centralizer", "Target.Centralizer.inducedByInner",
        "Target.Centralizer.Normalization", "Target.ByLabel",
        "Target.Character", "Target.unitTest", "Target.Dominates",
        "Target.Centralizer.neutral", "Target.Centralizer.Q",
        "Cartan.Based.Xmin.labelled", "Cartan.Based.Xmin.OrdinaryTarget",
        "Cartan.Based.Xmin.BranchTarget", "Cartan.Based.Xmin.OrdinaryMatch",
        "Cartan.Based.Xmin.RamifiedMatch", "Cartan.Based.Xmin.Joint",
        "Target.BasisAxis", "Cartan.Based.Xmin.SendsOne", "Cartan.Based.Xmin.imageOf",
    ]
    start = base.index("#print Liu1912.")
    end = base.index("#check ", start)
    return base[:start] + "".join(f"#print Liu1912.{name}\n" for name in selected) + "\n" + base[end:]


def main():
    check_source()
    names = verify.modules()
    sources = [Path(name + ".lean") for name in names]
    entries = [item for path in sources for item in verify.declarations(path)]
    expected = target_audit(names, entries)
    audit = Path("Audit.lean")
    if sys.argv[1:] == ["--write-audit"]:
        audit.write_text(expected)
        print(f"Generated {len(entries)} checks for {len(names)} modules.")
        return
    if sys.argv[1:] or audit.read_text() != expected:
        raise ValueError("Unexpected arguments or stale target Audit.lean")
    files = [*sources, audit, Path("verify_target.py"), Path("lake-manifest.json"),
             Path("lakefile.toml"), Path("lean-toolchain")]
    for path in files:
        print(digest(path), path)
    verify.run("lean", "--version")
    verify.run("lake", "--wfail", "build", *names)
    log = verify.run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
    verify.check_log(log, names, entries)
    for name in names:
        replay = verify.run("lake", "env", "leanchecker", "--verbose", name)
        if replay.splitlines().count(f"replaying {name}") != 1:
            raise ValueError(f"No unique confirmation for {name}")
        print(name, "replayed successfully.")
    print(f"Verified all {len(names)} target modules.")


if __name__ == "__main__":
    main()
