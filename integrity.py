"""Check manifest entries inside an extracted submission package."""
from pathlib import Path
import hashlib
import re

ROOT = Path(__file__).resolve().parent


def check():
    seen = set()
    for entry in (ROOT/"SHA256SUMS").read_text("utf8").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  ([^\r\n]+)", entry)
        if match is None:
            raise ValueError("Malformed manifest row")
        digest, name = match.groups()
        p = (ROOT/name).resolve()
        if p in seen or not p.is_relative_to(ROOT) or not p.is_file():
            raise ValueError("Duplicate, missing or invalid path "+name)
        if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            raise ValueError("SHA-256 mismatch for "+name)
        seen.add(p)
    for component in ("paper/Ruzsa60.pdf", "paper/Ruzsa60.tex", "formal/Reduction.lean",
                      "formal/Ruzsa60.lean", "formal/verify.py", "checks/reproduce.py"):
        if ROOT/component not in seen:
            raise ValueError("Required file missing from the manifest "+component)
    print("PASS", len(seen), "distributed files match SHA256SUMS")


if __name__ == "__main__":
    check()
