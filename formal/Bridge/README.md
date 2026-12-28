# Lean verification of the finite interval through 100 million

## Scope

The entry point is `Bridge.Complete`. The theorem is

```lean
Ruzsa.Bridge.section_eight :
  ∀ m : Nat, 0 < m → m ≤ 100000000 → Ruzsa.Good m
```

`Ruzsa.Good m` in `Basic.lean` asks for a duplicate-free list of natural
numbers below m. For every t below m, the list of all ordered pairs of
summands, mapped to their sums modulo m, must contain t between 1 and 60
times. This includes diagonal pairs. The result is limited to the finite
interval and has no implication for the optimality of 60.

## Reproduction

Keep this directory named `Bridge` under a writable project root. Use Lean
4.35.0 with the matching `lean` and `leanc` on PATH, plus Python 3.9 or later
for the build driver. The finite proof imports only Std and its own Bridge files. If the project
also contains Full, Labels or WindowCover, those geometry-related files
are separate from this verification. The driver restricts LEAN_PATH to
the project root and uses Lean's standard library from the installation.
Run from the parent directory.

```text
python Bridge/rebuild.py --jobs 1
```

The driver checks for Lean 4.35.0, then rebuilds every module in the
finite proof from source. The default is one compilation at a time. The option `--jobs 2` lets two
of the large independent checks run at once. The option `--generic-only`
stops after verifying the mathematical implications, elaborating the
tables and checking that the intervals join. That option does not prove
the final theorem. Use a clean copy of the sources to avoid stale compiled
objects or a stale shared library. The tested system was 64-bit Windows with Lean 4.35.0
(commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
Allow several GB of free memory. The recorded single-worker build took
about 20 minutes. The last command runs `lean Bridge/Audit.lean` and prints the statement,
the definition of Good and the axiom lists.

The build driver compiles C emitted directly by Lean from Basic, Histogram,
Triangle, Certificate and Row. It loads this library with Lean's
`--load-dynlib` option to accelerate evaluation. No handwritten C, C++,
precomputed boolean results or external arithmetic library is used to
discharge a goal. The inputs to the checker are specified in `Data.lean`.
No reference output file needs to be supplied.

## Logical and computational checks

1. `Basic.lean` proves the general passage from integer labels to a set of
   residues. A duplicate-free sublist retaining every distinct residue
   preserves positivity. Its ordered pairs form a sublist of the old pairs,
   so counts cannot increase. A run of H consecutive positive integer sums
   supplies all residues modulo m for m at most H.
2. `Histogram.lean` and `Triangle.lean` prove that reading the computed
   arrays gives the corresponding list multiplicities. The direct check
   uses ordered pairs. The ordinary histogram counts pairs of distinct
   list positions twice and the diagonal once. All counters have type Nat.
3. `Certificate.lean` verifies that at most three lifts suffice for each
   small fold. For the larger rows it checks the admissible support, the
   run of H positive counts, and the upper bound at each ordinary sum.
   Each supplied table d is checked to be nonincreasing. At an occupied
   index z of frequency c the test requires z ≤ d[c] and d[61-c] < z+L.
   If the positive counts at x and y sum to at least 61, these inequalities
   force y < x+L, so their difference cannot be m ≥ L. The support lies
   in [0,2L), so a target has at most two possible lifts.
4. `Row.lean` produces a concrete list for each set of parameters.
   The table of coefficients and all cutoff values in `Data.lean` are
   untrusted witnesses. Each resulting list has to pass the proved
   sufficiency test. Reconstruction of the manuscript's search procedure
   and a proof of primality of the supplied parameters are unnecessary
   for this existence theorem.
5. `Verify.lean` verifies the interval endpoints and gives the final
   implication conditional on the closed computations. `Initial.lean` covers
   1 through 4549. `Small.lean` adds ten rows through 36963. The 157
   remaining rows are split across `Batch00` through `Batch15`. Batches
   12 through 15 use separate `Leaf` files to keep memory use bounded.
   `Complete.lean` combines the checked results.

## Trust boundary

The generic lemmas Window.good, Row.sound and chain_sound use the usual
Lean foundations, reported by `#print axioms` as `propext`,
`Classical.choice` and `Quot.sound`. Closed calculations use
`native_decide`. Lean 4.35.0 prints a separate generated axiom for each
such calculation, for example
`Ruzsa.Bridge.checked_initial._native.native_decide.ax_1_1`.
The audit output therefore has a different shape from that produced by
Lean 4.19.0, which reported `Lean.ofReduceBool`.

In the recorded run, the axiom list for `section_eight` contains the
three standard axioms above and 51 generated facts. They come from
`checked_initial`, `checked_folds`, the twelve batch checks
`verified00` through `verified11`, and 37 one-row checks `checked120`
through `checked156`. The endpoint test `covers` uses kernel reduction. The full axiom
list appears in the main audit file under `evidence`.

These calculations depend on the Lean compiler, the generated code, the
native compiler and the runtime. The kernel checks the mathematical
implications using those generated facts. No handwritten axiom, external
result file or proof placeholder is required.
