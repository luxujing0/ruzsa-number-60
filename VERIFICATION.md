# Erdős–Turán in Finite Cyclic Groups — A Uniform Upper Bound of 60 for Ruzsa Numbers

Verification guide for the preprint by Xujing Lu. Open [the paper](paper/Ruzsa60.pdf)
or [its LaTeX source](paper/Ruzsa60.tex). All paths below are relative to the
directory containing this file. Run the commands in a fresh extraction.

See the [rights notice](LICENSE) before using the material. Third-party licenses are unchanged.

For a quick numerical example, open [the interactive check](checks/example.html)
in a browser. It runs locally without network access. Select the target with
60 representations to see the five nonzero terms in Section 9, or choose
the repeated-image example to see how 30 ordered label pairs give 24
distinct ordered pairs after projection. The page checks individual
targets, while the manuscript and the Lean files address every modulus.

## Claim and conventions

For each positive integer m, there is a subset A of the cyclic group of order
m such that each element has between one and 60 representations as a sum of
two members of A. Ordered pairs are counted, including the diagonal. A can
depend on m. The example attaining 60 concerns one constructed set, so it
does not show that the optimal bound is 60. The theorem concerns cyclic
groups and leaves the Erdős–Turán conjecture for integers open.

The manuscript proves the large-modulus prime input using P. Dusart,
[Proposition 6.8](https://arxiv.org/abs/1002.0442). The Lean code has an
explicit interface for this input. An additional, longer formal route uses
the pinned sources in [prime](prime/README.md). The latter is an alternative
to the published estimate in the mathematical argument. The Ruzsa
construction makes no claim of priority for any upstream analytic theorem.

## Choose a verification route

| Check | What it establishes | Prerequisites |
|---|---|---|
| `python integrity.py` | Every listed file matches the distributed SHA-256 manifest | Python 3.9+ |
| `python checks/transcripts.py` | Recorded runs have the expected terminal output and axiom reports | Python 3.9+ |
| `python checks/test_rejections.py` | Exercises the checkers on intentionally damaged copies of the input data | Python 3.9+ |
| `python checks/test_construct.py` | Provides a quick test of parameter boundaries and the example attaining 60 | Python 3.9+ |
| `python checks/certificates.py` | All 470 geometric leaves and both compressed interval scans, with row consistency checks | Python 3.9+ |
| `python checks/reproduce.py --examples --lean-tables` | Independent arithmetic and geometric calculations, C++ row histograms, 18 example enumerations and the explicit pairs | Python 3.9+, g++ or clang++ with C++17 |
| `python checks/verify_windows.py` | Additional sample comparisons with direct window intersections | Python 3.9+ |
| Lean `logic` | Reduction to seven finite tests and a prime theorem, the exact equality in Section 9 and the adjacent comparison, all without native decisions | Lean 4.35.0 and matching Mathlib |
| Lean `core` | All finite tests, the explicit finite range, the example, and the uniform implication with the prime input explicit | Same, with leanc and linker |
| Lean `full` | The uniform theorem including the prime input | Same, with 873 bundled upstream Lean modules built first |

A hash check detects changes to the distributed files. Neither hashes nor
transcript checks certify a theorem. The replay scripts do not import the supplied transcripts as
proofs. The C++ programs and the formal proof can be run independently of
one another. A complete replay can take several hours. Use a short path
on Windows and allow substantial free RAM and disk space.

## Independent arithmetic

The arithmetic programs use the Python standard library. Set `CXX` to the
path of the compiler if it is not on PATH. The driver builds in a temporary
directory and compares regenerated output with the supplied text files.
Omit `--examples` to skip the 18 full enumerations. The geometry and
parameter checks and all moduli through 100,000,000 still run.

To inspect individual subsets, use the following examples.

```text
python checks/construct.py 5000 --check
python checks/construct.py 119746461 --target 19076647
python checks/construct.py 100000000000000 --parameters
```

The second command generates the projected set in Section 9 and reports
44,969 distinct residues and 60 ordered representations. The set of 30
off-diagonal unordered pairs is in [pairs.csv](checks/pairs.csv).
Use `--output FILE` to save the sorted set to a new file. The full
`--check` option has quadratic running time in the size of the set and
uses an array with m entries. For big m, use `--parameters` or a single
`--target`. Parameter search uses trial division.

## Lean replay

Use official Lean 4.35.0, revision
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
The toolchain and Mathlib revision are fixed in `formal/lean-toolchain` and
`formal/lakefile.toml`. With elan, git, Lake and Python installed, enter
`formal` and run these preparation commands.

```text
lake update
lake exe cache get
lake env lean --version
```

For the additive argument alone, run either one of these commands in
`formal`. The second includes the first. Use Python 3.9 or later.

```text
lake env python -X utf8 -B verify.py --scope logic
lake env python -X utf8 -B verify.py --scope core --jobs 1
```

For the full route, run these two commands in `formal` instead. The first
materializes and verifies the archive of upstream sources, then compiles
the modules. It resumes from verified module receipts when repeated.
The second rebuilds all local proof modules and audits the declarations.
Use Python 3.11+ for the optional Windows provisioning scripts.
See [the analytic supplement](prime/README.md) for alternate setup and
dependency details.

```text
lake env python -X utf8 -B ../prime/prepare.py --jobs 1 --threads 2
lake env python -X utf8 -B verify.py --scope full --jobs 1
```

To replay the three final results after the full build, run

```text
lake env python -X utf8 -B replay_export.py --scope full --checker leanchecker-paranoid
```

The [full build](evidence/full.log) and the [full kernel replay](evidence/export-full.log)
are separate checks. The replay covered 169,560 theorem records and accepted
the 55 native facts as axioms alongside the three standard axioms. The
source build evaluates those 55 facts. The [independent arithmetic](evidence/arithmetic.log)
and [certificate checks](evidence/certificates.log) test the finite mathematics
separately. The recorded Lean4Lean runs cover the example, comparison,
logic and core exports. They do not cover the full analytic dependency chain.

The verification driver returns a nonzero exit status on a build failure,
unexpected dependency, or missing final statement. It overwrites generated
objects inside the extracted tree. To repeat a calculation with no prior
objects, start with a new extraction. Use the Python interpreter name on
your system, such as `python3`, in place of `python` where appropriate.
Build tools and the Mathlib cache are external dependencies.
The driver checks the selected Mathlib checkout against the pinned revision.
This check relies on Git or the marker written by the Windows setup. It
does not authenticate each installed binary. Use a clean environment.

## What to inspect

The [proof guide](PROOF_GUIDE.md) matches the argument with its files.
The [evidence](evidence/) directory records local checks. For each Lean
scope, read the printed theorem types and the axiom report as well as the
exit status. A finite calculation using `native_decide` trusts the Lean
compiler and runtime and, for the large histograms, the C toolchain.
The final bound uses 55 such decisions. The seven-test implication in
`Reduction.lean` uses only the three standard Lean axioms. No attempt is
made to identify compiled evaluation with kernel-only reduction.

### Rechecking exported proofs

After the corresponding build in the `formal` directory, a separate
process can export only the named theorems and their transitive proof
dependencies. For example, run the following commands.

```text
lake env python -X utf8 -B replay_export.py --scope logic --checker leanchecker-paranoid
lake env python -X utf8 -B replay_export.py --scope core --checker leanchecker-paranoid
```

The script checks the expected theorem and axiom names in the Lean 4.35.0
export and calls the selected Lean kernel replay executable with
`--from-export`. The temporary export is removed by default. Use
`--keep FILE` to save a new file. The scopes `example` and `comparison`
isolate the exact equality and the adjacent comparison, respectively.
Both are available after the logic build and need no native facts.
The core replay still accepts the 55 named native facts as axioms.
This additional check does not turn them into kernel reductions.
The default and paranoid replay programs come from the same Lean release.

For a second implementation of proof checking, use the bundled
[Lean4Lean](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Main.lean#L103-L117)
on the same export. The following commands use a new file in the
`formal` directory.

```text
lake env python -X utf8 -B replay_export.py --scope logic --checker leanchecker-paranoid --keep logic.ndjson
lake env lean4lean --import logic.ndjson
```

Each `second-*.log` in the evidence directory records a successful
Lean4Lean run. The matching `export-*.log` records the Lean kernel run.
Their byte counts and SHA-256 digests identify the same proof file.
The count of declarations includes definitions and can exceed the
number of theorems. The export parser and the treatment of axioms are
shared parts of the trust assumptions. Lean4Lean's import mode omits
the additional quotient check performed by the first checker.
Neither checker recomputes native decisions. The supplementary
arithmetic programs provide a separate check on those calculations.

## Manuscript and attribution

In `paper`, run `pdflatex -interaction=nonstopmode -halt-on-error Ruzsa60.tex`
twice or run `tectonic Ruzsa60.tex`. The two figures are included as vector
PDFs. Optional regeneration uses ReportLab and its bundled Vera fonts.
The report supplied to the project is credited in the paper. The paper
states how AI systems were used. The third-party analytic sources retain
their own attribution and licenses. The archive does not assign a new
license to them.
