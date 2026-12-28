"""Audit and replay selected Lean 4.35.0 theorem exports after verification."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

from verify import COMMIT, DECISIONS, PRIME, ROOT, STANDARD

TARGETS = {
    "logic": ["Dusart", "--", "Ruzsa.uniform_60_of_checks", "Ruzsa.finite_60_of_checks",
              "Ruzsa.uniform_60_of_checks_and_dusart"],
    "core": ["Applications", "Example", "--", "Ruzsa.uniform_60_set_of_gap",
             "Ruzsa.finite_60_set", "Ruzsa.Example.attained", "Ruzsa.adjacent_45_of_gap",
             "Ruzsa.uniform_60_of_dusart"],
    "example": ["Example", "--", "Ruzsa.Example.lower", "Ruzsa.Example.upper",
                "Ruzsa.Example.attained", "Ruzsa.Example.score_vector"],
    "comparison": ["Comparison", "--", "Ruzsa.adjacent_comparison", "Ruzsa.adjacent_of_uniform"],
    "full": ["Uniform", "--", "Ruzsa.uniform_60", "Ruzsa.number_le_60", "Ruzsa.adjacent_45"],
}


def inspect_export(path, scope):
    """Cross-check the names of the exported theorems and all axiom records."""
    wanted = TARGETS[scope]
    remaining = set(wanted[wanted.index("--")+1:])
    expected = STANDARD | (DECISIONS if scope in ("core","full") else set())
    names = {0:""}
    axioms = set()
    ntheorems = 0
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        sha.update(header)
        if json.loads(header)["meta"]["lean"]["githash"] != COMMIT:
            raise ValueError("Unexpected Lean release in the export")
        for raw in stream:
            sha.update(raw)
            # The pinned exporter emits one compact JSON record per line, with sorted keys.
            if not raw.startswith((b'{"in":',b'{"thm":',b'{"axiom":')):
                continue
            row = json.loads(raw)
            if "in" in row:
                part = row["str"] if "str" in row else row["num"]
                prefix = names[part["pre"]]
                tail = part["str"] if "str" in part else str(part["i"])
                names[row["in"]] = prefix+"."+tail if prefix else tail
            elif "axiom" in row:
                a = names[row["axiom"]["name"]]
                if a in axioms or a not in expected or row["axiom"]["isUnsafe"]:
                    raise ValueError("Unexpected axiom "+a)
                axioms.add(a)
            else:
                ntheorems += 1
                remaining.discard(names[row["thm"]["name"]])
    if remaining or axioms != expected:
        raise ValueError(("Unexpected export",remaining,expected-axioms))
    print("bytes",path.stat().st_size,"SHA-256",sha.hexdigest(),flush=True)
    print(ntheorems,"theorem records,",len(axioms),"axiom records,",
          len(axioms-STANDARD),"native facts. All targets found.",flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--checker", choices=["leanchecker","leanchecker-paranoid"], default="leanchecker")
    scopes = [s for s in TARGETS if s != "full" or (PRIME/"prepare.py").is_file()]
    ap.add_argument("--scope", choices=scopes, default="logic")
    ap.add_argument("--keep", type=Path, help="save the NDJSON export to a new file")
    args = ap.parse_args()
    targets = TARGETS[args.scope]
    for mod in targets[:targets.index("--")]:
        if not (ROOT/(mod+".olean")).is_file():
            raise SystemExit("Compile "+mod+" first.")
    if shutil.which("leanexport") is None or shutil.which(args.checker) is None:
        raise SystemExit("The selected checker and leanexport must be on PATH")
    paths = [str(ROOT)]
    if args.scope == "full":
        paths += [str(PRIME), str(PRIME/"Upstream"/"compiled")]
    paths += [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH","").split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ["LEAN_NUM_THREADS"] = "1"
    with TemporaryDirectory(dir=ROOT) as tmp:
        export = args.keep.resolve() if args.keep else Path(tmp)/"proof.ndjson"
        started = time.monotonic()
        print("Exporting",*targets,flush=True)
        with export.open("xb") as stream:
            subprocess.run(["leanexport",*targets],stdout=stream,cwd=ROOT,check=True)
        inspect_export(export,args.scope)
        print("Rechecking with",args.checker,"--from-export",flush=True)
        subprocess.run([args.checker,"--from-export",str(export)],check=True,cwd=ROOT)
        print("PASS",args.scope,args.checker,round(time.monotonic()-started,1),"seconds",flush=True)


if __name__ == "__main__":
    main()
