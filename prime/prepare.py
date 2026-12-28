"""Materialize the bundled, hashed source closure and build it using pinned Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

BASE = Path(__file__).resolve().parent / "Upstream"


def unpack():
    archive = BASE/"source.zip"
    manifest = json.loads((BASE/"graph.json").read_text(encoding="utf8"))
    digest = (BASE/"source.sha256").read_text(encoding="ascii").split()[0]
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        raise ValueError("Mismatched upstream source archive")
    expected = {v["home"]+"/"+k.replace(".", "/")+".lean": v["sha"]
                for k, v in manifest.items()}
    if len(expected) != 873:
        raise ValueError("Expected exactly 873 modules")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        if len(names) != len(set(names)) or {n for n in names if n.endswith(".lean")} != set(expected):
            raise ValueError("The archive contents differ from the selected import closure")
        for name in names:
            out = (BASE/name).resolve()
            if not name.startswith(("grh/","sch/")) or not out.is_relative_to(BASE):
                raise ValueError("Unexpected member "+name)
            raw = z.read(name)
            if name in expected and hashlib.sha256(raw).hexdigest() != expected[name]:
                raise ValueError("Unexpected source "+name)
            if out.exists():
                if out.read_bytes() != raw:
                    raise ValueError("Existing file differs from the pinned source "+name)
            else:
                out.parent.mkdir(exist_ok=True, parents=True)
                out.write_bytes(raw)
    print("PASS 873 pinned Lean modules and accompanying attribution files", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unpack-only", action="store_true")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--jobs", type=int, choices=[1,2,3], default=1)
    parser.add_argument("--threads", type=int, choices=[1,2,3,4], default=2)
    parser.add_argument("--from-scratch", action="store_true")
    args = parser.parse_args()
    unpack()
    if args.unpack_only:
        return
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH","").split(os.pathsep) if p]
    if not paths:
        raise SystemExit("Run with lake env from the formal directory, or set up the pinned Windows toolchain.")
    if not args.plan:
        sys.path.insert(0, str(BASE.parents[1]/"formal"))
        from verify import check_mathlib
        check_mathlib(paths)
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ["PYTHONUTF8"] = "1"
    cmd = [sys.executable,"-B","build.py","--jobs",str(args.jobs),"--threads",str(args.threads)]
    if args.plan:
        cmd.append("--plan")
    if args.from_scratch:
        cmd.append("--from-scratch")
    subprocess.run(cmd, cwd=BASE, check=True)


if __name__ == "__main__":
    main()
