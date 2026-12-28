"""Verify the submitted proofs from source using Lean 4.35.0 and pinned Mathlib.

Examples from the formal directory (after installing the dependencies)
    lake env python verify.py --scope logic
    lake env python verify.py --scope core
    lake env python verify.py --scope full

The full run also needs the two pinned prime-interval dependencies in
../prime/Upstream/compiled. See ../README.md. All runs rebuild the selected
local proof modules and audit the final statements. Use a fresh directory.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PRIME = ROOT.parent / "prime"
VERSION = "4.35.0"
COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LOGIC = """
Geo.Triangle Geo.Trees Geo.Intervals Geo.Score Geo.Formula Geo.Window
Geo.Spacing Geo.Ends Geo.Arcs Geo.TwoEnds Bridge.Full Geo.Vertical Geo.Check
Bridge.WindowCover Bridge.Labels Roots.Roots Roots.Carry Roots.Aggregate
Params.Arithmetic Params.Ray Params.Finite Params.Selection Params.Scaled
Params.Lifts Params.Combined Params.Points Params.Cover Roots.OneLift
Projection Standard Reduction Dusart ProjectedSet Example Comparison
""".split()
CORE = "Geo.Decisions Params.Decisions Ruzsa60 Applications".split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def generated(prefix, names):
    return {"Ruzsa."+prefix+"."+name+"._native.native_decide.ax_1_1" for name in names}


BRIDGE = generated("Bridge", ["checked_initial", "checked_folds"] +
                   [f"verified{i:02d}" for i in range(12)] +
                   [f"checked{i}" for i in range(120,157)])
GEO = generated("Geo", ["domainA", "domainB"])
SCANS = generated("Params", ["middle_check", "prime_check"])
DECISIONS = BRIDGE | GEO | SCANS


def check_mathlib(paths):
    """Check the checkout selected by LEAN_PATH in the two documented setups."""
    for entry in paths:
        base = Path(entry).resolve()
        if not (base/"Mathlib").is_dir() and not (base/"Mathlib.olean").is_file():
            continue
        if not (base/"Mathlib"/"Data"/"ZMod"/"Basic.olean").is_file():
            raise RuntimeError("Incomplete Mathlib import path. Install the pinned cache first.")
        root = next((p for p in base.parents if (p/"Mathlib.lean").is_file()), None)
        if root is None:
            raise RuntimeError("Cannot locate the Mathlib checkout supplying the object files.")
        if (root/".git").exists():
            revision = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"],
                                               text=True).strip()
        elif (root/".source-commit").is_file():
            revision = (root/".source-commit").read_text(encoding="utf8").strip()
        else:
            raise RuntimeError("Cannot identify the Mathlib revision.")
        if revision != MATHLIB:
            raise RuntimeError("Expected Mathlib "+MATHLIB+", found "+revision)
        print("Mathlib revision", revision, flush=True)
        return
    raise RuntimeError("Mathlib is absent from LEAN_PATH. Run the documented setup first.")


def run(*args, cwd=ROOT, capture=False):
    start = time.monotonic()
    print("+", *("python" if x == sys.executable else x for x in args), flush=True)
    proc = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.STDOUT, encoding="utf8" if capture else None)
    if capture:
        print(proc.stdout, flush=True)
    proc.check_returncode()
    print(f"  {time.monotonic()-start:.1f} seconds", flush=True)
    return proc.stdout


def compile_modules(modules, cwd=ROOT):
    for mod in modules:
        name = mod.replace(".", "/")
        run("lean", "-j2", "-s", "65536", "-o", name+".olean", name+".lean", cwd=cwd)


def parse_audit(result):
    entries = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result, re.S)
    if "sorryAx" in result or "error:" in result or "declaration uses" in result:
        raise RuntimeError("Axiom or compiler diagnostics need review")
    audit = {}
    for name, ax in entries:
        if name in audit:
            raise RuntimeError("Duplicate axiom report for "+name)
        audit[name] = {x.strip() for x in ax.split(",")}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result):
        audit[name] = set()
    if not audit:
        raise RuntimeError("Missing Lean axiom output")
    return audit


def verify_audit(result, expected):
    reports = parse_audit(result)
    for name, additions in expected.items():
        required = STANDARD | additions
        if name not in reports or reports[name] != required:
            raise RuntimeError(f"Unexpected axiom report for {name}: {reports.get(name)}")
    for name, facts in reports.items():
        allowed = STANDARD | expected.get(name, set())
        if not facts <= allowed:
            raise RuntimeError(f"Unexpected dependencies of {name}: {facts-allowed}")
    print("PASS", len(reports), "axiom reports", flush=True)


def inspect(name):
    return run("lean", "-j2", "-s", "65536", name+".lean", capture=True)


def audit_requirements():
    logic = {
        "Ruzsa.finite_60_of_checks": set(),
        "Ruzsa.uniform_60_of_checks": set(),
        "Ruzsa.gap_of_dusart": set(),
        "Ruzsa.uniform_60_of_checks_and_dusart": set(),
        "Ruzsa.Example.lower": set(),
        "Ruzsa.Example.upper": set(),
        "Ruzsa.Example.attained": set(),
        "Ruzsa.adjacent_comparison": set(),
        "Ruzsa.adjacent_of_uniform": set(),
    }
    core = {"Ruzsa."+name: DECISIONS for name in (
        "checks", "finite_60", "uniform_60_of_gap", "uniform_60_of_short_intervals",
        "uniform_60_of_cubes", "finite_60_set", "uniform_60_set_of_gap")}
    core.update({"Ruzsa.Bridge.section_eight": BRIDGE,
                 "Ruzsa.Example.lower": set(), "Ruzsa.Example.attained": set()})
    applications = {
        "Ruzsa.adjacent_comparison": set(),
        "Ruzsa.adjacent_of_uniform": set(),
        "Ruzsa.number_le_60_of_gap": DECISIONS,
        "Ruzsa.adjacent_45_of_gap": DECISIONS,
        "Ruzsa.uniform_60_of_dusart": DECISIONS,
        "Ruzsa.Example.counts": GEO,
    }
    full = {
        "Ruzsa.Params.primeGap435": set(),
        "Ruzsa.uniform_60_of_evaluations": set(),
        "Ruzsa.uniform_60": DECISIONS,
        "Ruzsa.number_le_60": DECISIONS,
        "Ruzsa.adjacent_45": DECISIONS,
    }
    return {"LogicAudit": logic, "Audit": core, "ApplicationsAudit": applications,
            "UniformAudit": full}


def check_module(name):
    verify_audit(inspect(name), audit_requirements()[name])


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=1,
                        help="concurrency for the largest independent numerical tests")
    scopes = ["logic", "core", "full"] if (PRIME/"prepare.py").is_file() else ["logic", "core"]
    parser.add_argument("--scope", choices=scopes, default="core")
    args = parser.parse_args()
    paths = [str(ROOT)]
    if args.scope == "full":
        paths += [str(PRIME), str(PRIME/"Upstream"/"compiled")]
    old = os.getenv("LEAN_PATH","")
    if old:
        paths += [str(Path(p).resolve()) for p in old.split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ["PYTHONUTF8"] = "1"
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    version = run("lean", "--version", capture=True)
    if "version "+VERSION+"," not in version or COMMIT not in version:
        raise SystemExit("Expected official Lean "+VERSION+", found "+version)
    check_mathlib(paths)
    t0 = time.monotonic()
    if args.scope == "full":
        compile_modules(["Ruzsa.RayAnalytic", "Ruzsa.PrimeGap"], cwd=PRIME)
        run(sys.executable, "-B", "audit_prime.py", cwd=PRIME)
    opts = ["--generic-only"] if args.scope == "logic" else []
    run(sys.executable, "-B", "Bridge/rebuild.py", "--jobs", str(args.jobs), *opts)
    compile_modules(LOGIC)
    check_module("LogicAudit")
    if args.scope != "logic":
        compile_modules(CORE)
        check_module("Audit")
        check_module("ApplicationsAudit")
    if args.scope == "full":
        compile_modules(["UniformLogic", "Uniform"])
        check_module("UniformAudit")
    print(f"PASS Lean {VERSION}, scope {args.scope}, {time.monotonic()-t0:.1f} seconds")
    if args.scope == "logic":
        print("The seven numerical checks and PrimeGap are explicit premises.")
    elif args.scope == "core":
        print("All finite checks passed. The uniform theorem still takes PrimeGap explicitly.")
    else:
        print("All positive moduli. No prime hypothesis. Native facts:", len(DECISIONS))


if __name__ == "__main__":
    main()
