"""Check completeness and consistency of the recorded runs. No theorem is proved by a log."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"formal"))
import verify
from replay_export import TARGETS

CORE = ("logic.log", "core.log", "applications.log", "arithmetic.log", "certificates.log",
        "constructor.log", "windows.log", "export-logic.log", "export-core.log",
        "export-comparison.log", "export-example.log")
FULL = ("prerequisites.log", "prime.log", "full.log")
PRIME_PASS = "PASS: 873 upstream receipts and four standard axiom reports"
APP_PASS = "PASS core audit including the adjacent comparison and the statement of Dusart"


def check(name, data):
    data = data.replace("\r\n", "\n").strip()
    lines = data.splitlines()

    def require(condition):
        if not condition:
            raise ValueError("Incomplete or inconsistent transcript "+name)

    require(lines and not re.search(r"Traceback \(most recent call last\)|sorryAx|"
                                    r"^FAILED\b|(?:^|:\s*)error:|declaration uses .sorry.",
                                    data, re.M))
    if name in ("logic.log", "core.log", "full.log", "applications.log"):
        expected = verify.audit_requirements()
        if name == "logic.log":
            expected = {"LogicAudit": expected["LogicAudit"]}
        elif name != "full.log":
            del expected["UniformAudit"]
        for mod, requirements in expected.items():
            marker = "+ lean -j2 -s 65536 "+mod+".lean\n"
            require(data.count(marker) == 1)
            section = data.split(marker)[1].split("\n+ ", 1)[0]
            capture = StringIO()
            with redirect_stdout(capture):
                verify.verify_audit(section, requirements)
            require(capture.getvalue().strip() in section.splitlines())
        if name == "applications.log":
            require(lines[-1] == APP_PASS)
        else:
            scope = name[:-4]
            require("Mathlib revision "+verify.MATHLIB in lines)
            require(verify.COMMIT in data)
            require(re.fullmatch(r"PASS Lean 4\.35\.0, scope "+scope+r", \d+\.\d seconds", lines[-2]))
            if scope == "logic":
                require(lines[-1] == "The seven numerical checks and PrimeGap are explicit premises.")
                require("--generic-only" in data and "--load-dynlib" not in data)
                require("._native.native_decide." not in data)
            elif scope == "full":
                require(PRIME_PASS in lines)
                marker = "+ python -B audit_prime.py\n"
                require(data.count(marker) == 1)
                analytic = data.split(marker)[1].split("\n+ ", 1)[0]
                require(analytic.count(PRIME_PASS) == 1)
                check("prime.log", analytic.split(PRIME_PASS)[0]+PRIME_PASS)
                require(lines[-1] == "All positive moduli. No prime hypothesis. Native facts: 55")
            else:
                require(lines[-1] == "All finite checks passed. The uniform theorem still takes PrimeGap explicitly.")
    elif name == "prime.log":
        require("built 873 errors [] unresolved 0" in lines and lines[-1] == PRIME_PASS)
        require("resume 873 pending 0 " in data and verify.COMMIT in data)
        ax = verify.parse_audit(data)
        require(set(ax) == {"riemannHypothesis", "SchoenfeldRH.schoenfeld_large_of_RH",
                            "Ruzsa.Params.interval_from_schoenfeld", "Ruzsa.Params.primeGap435"})
        require(all(v == verify.STANDARD for v in ax.values()))
    elif name == "prerequisites.log":
        require(lines[0] == "PASS 873 pinned Lean modules and accompanying attribution files")
        require("Modules 873 critical path 55 roots 34" in lines)
        require(lines[-1].startswith("critical starting set "))
    elif name.startswith("export-"):
        scope = name[7:-4]
        require(scope in TARGETS and lines[0] == "Exporting "+" ".join(TARGETS[scope]))
        native = 55 if scope in ("full", "core") else 0
        require(re.fullmatch(r"PASS "+scope+r" leanchecker-paranoid \d+\.\d seconds", lines[-1]))
        require("Lean default kernel accepts the solution" in lines)
        require(f"{3+native} axiom records, {native} native facts. All targets found." in data)
        require(re.search(r"^bytes [1-9]\d* SHA-256 [0-9a-f]{64}$", data, re.M))
    elif name.startswith("second-"):
        scope = name[7:-4]
        require(scope in TARGETS and len(lines) >= 7)
        first_name = "export-"+scope+".log"
        first = (BASE/"evidence"/first_name).read_text(encoding="utf-8-sig")
        check(first_name, first)
        require(lines[:3] == first.splitlines()[:3])
        require(lines[3] == "Identical SHA-256 to "+first_name)
        require(lines[4] == "Rechecking with lean4lean --import")
        require(all(re.fullmatch(r"\[anonymous\]:[a-zA-Z]+Decl .+: lean4lean took \d+", line)
                    for line in lines[5:-2]))
        require(re.fullmatch(r"checked [1-9]\d* declarations", lines[-2]))
        require(int(lines[-2].split()[1]) >= int(lines[2].split()[0]))
        require(re.fullmatch(r"PASS "+scope+r" lean4lean \d+\.\d seconds", lines[-1]))
    elif name == "arithmetic.log":
        require(lines[-1] == "PASS")
        for stem in ("geometry60", "parameters60", "bridge60", "lattice", "witness"):
            require(stem+" matches " in data)
        require("157 cap tables checked against reconstructed extrema" in data)
    elif name == "constructor.log":
        require(lines[-1] == "PASS 44969 distinct residues, 30 off-diagonal unordered pairs, 60 ordered pairs")
        require("PASS 334 row endpoint lookups" in lines and "PASS constructor reproduces 18 set sizes and 36 extremal counts" in lines)
    elif name in ("certificates.log", "windows.log"):
        require(lines[-1] == "PASS")
        for region in "AB":
            for i in range(10):
                require(sum(row.startswith(f"{region} {i} ") for row in lines) == 1)
        if name == "certificates.log":
            require("Middle 87443 checked through 457432496" in lines)
            require("Primes 1542 checked through 11254161847105852586" in lines)
            require(sum(map(int, re.findall(r"leaves (\d+)", data))) == 470)
        else:
            require("lifts and patterns 45 664" in lines)
    else:
        raise ValueError("Unexpected transcript "+name)


def files(full):
    paths = CORE
    if full:
        paths += FULL
        if (BASE/"evidence"/"export-full.log").is_file():
            paths += ("export-full.log",)
    for scope in TARGETS:
        if scope == "full" and not full:
            continue
        filename = "second-"+scope+".log"
        if (BASE/"evidence"/filename).is_file():
            paths += (filename,)
    return paths


if __name__ == "__main__":
    names = files((BASE/"prime"/"prepare.py").is_file())
    for filename in names:
        check(filename, (BASE/"evidence"/filename).read_text(encoding="utf-8-sig"))
    print("PASS", len(names), "recorded runs. Replay the proofs to check the mathematics.")
