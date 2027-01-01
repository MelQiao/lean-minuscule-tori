"""After the main build, run from Phase3 with lake env python3 -B checks/verify_examples.py."""
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_arrow import check_inputs, digest, verify


def main():
    check_inputs()
    names = ["Correction", "UseFibre", "ActualSwap"]
    sources = [Path("checks") / f"{m}.lean" for m in names]
    files = [*sources, Path("checks/verify_examples.py")]
    manifest = "".join(f"{digest(path)}  {path}\n" for path in sorted(files))
    if Path("checks/examples.sha256").read_text() != manifest:
        raise ValueError("Examples differ from checks/examples.sha256")
    if set(sources) != set(Path("checks").glob("*.lean")):
        raise ValueError("Examples and file list disagree")
    print(manifest, end="")
    entries = [item for path in sources for item in verify.declarations(path)]
    out = Path(".lake/usage")
    out.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(out.resolve()) + os.pathsep + os.environ["LEAN_PATH"]
    args = ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
    for name, source in zip(names, sources):
        verify.run(*args, "-R", "checks", "-o", str(out / f"{name}.olean"), str(source))
    base = verify.audit_text(names, entries)
    audit = out / "AuditExamples.lean"
    audit.write_text(base[:base.index("#print Liu1912.")] + base[base.index("#check "):])
    log = verify.run(*args, str(audit))
    verify.check_log(log, names, entries)
    for name in names:
        replay = verify.run("leanchecker", "--verbose", name)
        if replay.splitlines().count(f"replaying {name}") != 1:
            raise ValueError(f"No unique confirmation for {name}")
        print(name, "replayed successfully.")


if __name__ == "__main__":
    main()
