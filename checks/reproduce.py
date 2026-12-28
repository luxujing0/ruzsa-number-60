"""Build and run the Ruzsa 60 certificates in a temporary subdirectory.

Use python reproduce.py for the proof; add --examples for the direct
enumerations. All reference outputs are read, never overwritten.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          check=True).stdout


def match(stem, content):
    expected = (HERE/(stem+".txt")).read_text(encoding="utf-8-sig")
    if content.splitlines() != expected.splitlines():
        raise RuntimeError("Output differs from reference for "+stem)
    print(stem, "matches", len(expected.splitlines()), "reference lines", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", action="store_true")
    parser.add_argument("--lean-tables", action="store_true",
                        help="also compare the supplied Lean tables with the C++ histograms")
    args = parser.parse_args()
    cc = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("Set CXX to the path of a C++17 compiler (g++ or clang++).")
    print("Python", sys.version.split()[0], flush=True)
    print(run([cc, "--version"], HERE).splitlines()[0], flush=True)
    for stem in ("geometry60", "parameters60"):
        match(stem, run([sys.executable, str(HERE/(stem+".py"))], HERE))
    names = ["bridge60"]
    if args.examples:
        names.append("lattice")
    with tempfile.TemporaryDirectory(prefix="build-", dir=HERE) as tmp:
        for stem in names:
            exe = Path(tmp)/(stem+(".exe" if os.name == "nt" else ""))
            cmd = [cc, "-std=c++17", "-O3", "-Wall", "-Wextra", "-Wpedantic"]
            if os.name == "nt" and "clang" not in str(cc).lower():
                cmd.append("-save-temps=obj")
            print("Building and running", stem, flush=True)
            subprocess.run(cmd+["../"+stem+".cpp", "-o", exe.name],
                           cwd=tmp, check=True)
            if stem == "bridge60" and args.lean_tables:
                from certificates import check_extrema
                lines = run([str(exe), "--caps"], tmp).splitlines()
                check_extrema(line for line in lines if line.startswith("caps "))
                match(stem, "\n".join(line for line in lines if not line.startswith("caps ")))
            else:
                match(stem, run([str(exe)], tmp))
    if args.examples:
        match("witness", run([sys.executable, str(HERE/"witness.py")], HERE))
    print("PASS")


if __name__ == "__main__":
    main()


