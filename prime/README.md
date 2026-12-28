# Prime-interval supplement

## Why this directory is separate

The paper uses the established short-interval theorem of P. Dusart,
[Proposition 6.8](https://arxiv.org/abs/1002.0442), on real arguments.
For the Lean interface only the following weaker assertion is required.
For every integer x ≥ 512,000,000 there is a prime p with
x < p and 10,000p ≤ 10,076x. The core proof takes this statement as
an explicit argument. This directory gives an alternative proof for the
machine replay. It does not implement Dusart's proof.

[RayAnalytic.lean](Ruzsa/RayAnalytic.lean) turns the large-x form of
Schoenfeld's estimate for the Chebyshev function ψ into the required
interval. For y ≥ 512,000,000 its elementary error estimates give

    |ψ(y) − y| < y/500
    ψ(y) − θ(y) ≤ 3y/1000.

Thus θ(x) < 1.002x and θ(1.0076x) > 0.995·1.0076x > 1.002x.
Strict increase between the endpoints requires the claimed prime.
[PrimeGap.lean](Ruzsa/PrimeGap.lean) supplies the analytic estimate by
composing two publicly available Lean declarations, pinned below.

This dependency is substantial. One upstream declaration has the type
`RiemannHypothesis` from Mathlib, and the other supplies a conditional
Schoenfeld estimate. The manuscript does not rely on acceptance of a
new result about the Riemann hypothesis. For the analytic step a reader
may instead verify the short application of Dusart in Sections 7 and 9
and use only the core package. The upstream analytic proofs are credited
to their own authors. They are not results of the Ruzsa project.

## Source provenance

* The [compact GRH source](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
  supplies `riemannHypothesis` in module `Main`. The selected closure
  contains 794 files. Copyright 2026 Anthropic, PBC. The upstream
  documentation credits Levent Alpöge and Claude.
* The [Schoenfeld source](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627)
  supplies `SchoenfeldRH.schoenfeld_large_of_RH`. The selected closure
  contains 79 files. Copyright 2026 Andrew V. Sutherland, with additional
  upstream acknowledgments in its NOTICE and THIRD_PARTY.md.
* A related public [build recipe](https://math.mit.edu/~drew/shortgrh/)
  describes the two ingredients. An example of using this route for
  prime intervals is the [primes-between-cubes project](https://github.com/okcd00/primes-between-cubes/tree/642830bf082e5e6862e79a1b82ee1cd9e8d256e7).
  No prime-between-cubes theorem or imported table of prime intervals is
  used here.
* Both upstream source trees are distributed under Apache 2.0.
  [source.zip](Upstream/source.zip) contains the unmodified selected Lean
  files plus notices, attribution and project information. The prefix
  `grh-compact/src/` has been removed to place the imported modules under
  the search root `grh/`. See `grh/LICENSE`, `grh/NOTICE`, `grh/ATTRIBUTION.md`,
  `sch/LICENSE`, `sch/NOTICE` and `sch/THIRD_PARTY.md` after unpacking.
  This is the required subset of each upstream tree. Some links in the
  original README files point to material in the complete repositories.

[graph.json](Upstream/graph.json) gives the dependency list and SHA-256
digest for each Lean file. [sources.py](Upstream/sources.py) records
the repository revisions, original archive digests and selection process.
It is optional. To independently reconstruct the graph, copy that script
alone to a new empty directory and run it there. It downloads the pinned
archives. Compare the resulting graph as a JSON object, since platforms
may differ in line endings. This is separate from the local replay.

## Build from the bundled sources

In the sibling `formal` directory, after the setup described in the
[verification guide](../VERIFICATION.md), run the following commands.

```text
lake env python -X utf8 -B ../prime/prepare.py --jobs 1 --threads 2
lake env python -X utf8 -B verify.py --scope full --jobs 1
```

The first command checks and unpacks the source archive, then compiles
the upstream sources in dependency order. Pass `--unpack-only` to
check the archive without compiling, or `--plan` to inspect the graph.
One job is conservative. Two jobs can improve throughput when enough
RAM is available. The second command builds the interval proof, runs
[audit_prime.py](audit_prime.py), then rebuilds and audits the additive
proof and its corollary. A run with missing upstream modules fails.

On Windows the scheduler waits for free physical memory before launching
new compilations. The default threshold for one launch is 9,300 MiB,
with a disk reserve of 11 GiB. The memory gate is not active on other
platforms. Do not equate these guards with total storage or peak RAM
requirements. The test computer has 32 GiB of RAM. Use a short path
and a file system with space for the Lean installation, Mathlib, its
cache and compiled objects. A full run may take hours. To resume, rerun
the first command after ensuring that no other build is writing to the
same directory. It checks receipts for source hashes, internal dependencies,
compiler version, flags and generated object hashes. The receipts do not
cover the contents of the external Mathlib cache. After replacing the
compiler, Mathlib checkout or its cached objects, use a fresh extraction
or pass `--from-scratch` to `prepare.py`. The driver checks the revision
selected by the import path before compiling. That check alone cannot
detect local changes to a checkout or a compiled library.

### Alternative Windows setup without a global Lean installation

The scripts in `windows/` use a private compiler and local Mathlib cache.
They require PowerShell 7, Python 3.11+ with requests, internet access
and a tar.exe with Zstandard support. Starting at the package root, check
the exit status after each command.

```powershell
Set-Location prime/windows
python -B provision.py
. ./env.ps1
python -B cache35.py
Set-Location ../../formal
python -B ../prime/prepare.py --jobs 1 --threads 2
python -B verify.py --scope full --jobs 1
```

The compiler archive and source pins are in [versions.json](versions.json).
The Windows cache script compares the 9,031 module names and official
Mathlib cache keys against a fixed SHA-256 digest. It sorts the rows
and normalizes line endings before making this comparison. The cache
contents and their provider are still part of the trusted setup. No compiler,
prebuilt objects or Mathlib binaries are included in this supplement.
`--scope core` needs only the compiler and Mathlib, so the preparation
of the 873 modules can be skipped in that case.

## What the audit does

The audit checks that all 873 selected modules have consistent build
receipts and that the diagnostic logs have no proof placeholders or
compilation errors. It then checks the axiom reports for the two upstream
theorems, the analytic implication and the final prime interval. The
expected set for each of these four declarations is exactly
`propext`, `Classical.choice` and `Quot.sound`.
This is a Lean build and dependency audit. It does not claim a human
review of each upstream file or certification of upstream priority.
