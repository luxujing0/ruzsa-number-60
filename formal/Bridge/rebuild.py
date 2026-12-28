"""Build the standalone Lean 4.35.0 finite verification in a directory containing Bridge/."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
BASE = ["Basic", "Histogram", "Triangle", "Certificate", "Row"]
LIB = "Bridge/BridgeNative" + (".dll" if os.name == "nt" else ".dylib" if sys.platform == "darwin" else ".so")

def invoke(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)

def compile_module(name, emit_c=False, native=False):
    t = time.monotonic()
    flags = ["--load-dynlib=" + LIB] if native else []
    path = "Bridge/" + name
    if emit_c:
        flags.extend(["-c", path + ".c"])
    invoke("lean", *flags, "-o", path + ".olean", path + ".lean")
    print(f"Verified {name} in {time.monotonic()-t:.2f}s", flush=True)

def batch(i):
    if i>=12:
        for j in range(7 if i==15 else 10):
            compile_module(f"Leaf{i}{j}", native=True)
    compile_module(f"Batch{i:02d}", native=i<12)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=[1,2], default=1,
                        help="max simultaneous independent proof processes")
    parser.add_argument("--generic-only", action="store_true",
                        help="stop after the generic implications and row adjacency")
    options = parser.parse_args()
    os.environ["LEAN_PATH"] = str(ROOT)
    os.environ["MIMALLOC_PURGE_DELAY"] = "0"
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.35.0,"):
        raise SystemExit("Use Lean 4.35.0 with its matching leanc")
    for name in BASE:
        compile_module(name, emit_c=True)
    compile_module("Data")
    compile_module("Verify")
    if options.generic_only:
        return
    flags = [] if os.name=="nt" else ["-fPIC"]
    invoke("leanc", "-O3", "-shared", *flags, "-o", LIB, *("Bridge/"+x+".c" for x in BASE))
    compile_module("Initial", native=True)
    compile_module("Small", native=True)
    # Finish the batches with several rows per process before the high-memory
    # single-row tasks. This keeps the memory requirement predictable.
    for i in range(12):
        batch(i)
    with ThreadPoolExecutor(max_workers=options.jobs) as pool:
        list(pool.map(batch,[15,14,13,12]))
    compile_module("Complete")
    invoke("lean", "Bridge/Audit.lean")

if __name__ == "__main__":
    main()
