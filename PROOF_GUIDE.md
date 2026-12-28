# Guide to the verification

## Reading the theorem

The Lean namespace is `Ruzsa`. For m positive, `ZMod m` is the intended
cyclic group. A `Finset` has distinct elements. In `uniform_60`, the product
`A ×ˢ A` is the set of ordered pairs. A filter keeps precisely those with
sum t. The cardinality is taken after the filter. The quantifier over A
comes after the quantifier over m and before the quantifier over t.

The proof first works with duplicate-free lists of natural representatives
below m in [Bridge/Basic.lean](formal/Bridge/Basic.lean). The conversion to
sets in the group is [Good.to_finset](formal/Standard.lean).
[Comparison.lean](formal/Comparison.lean) defines `number m` as the infimum
of the attainable integer bounds and proves it is attained for positive m.
The whole group is a witness to nonemptiness. The formal statement in
[UniformAudit.lean](formal/UniformAudit.lean) also checks the result against a
fresh expression written with `Finset.product` and `Set.Icc`, without a
project-specific predicate.

| Scope | Declaration | Remaining mathematical input |
|---|---|---|
| logic | `finite_60_of_checks` | Seven finite tests, up to 11,194,859,520,000,000,000 |
| logic | `uniform_60_of_checks` | The seven tests and `Params.PrimeGap` |
| logic | `uniform_60_of_checks_and_dusart` | The seven tests and the real-variable statement of Dusart's Proposition 6.8 |
| logic | `Example.attained` | None for this basis and target |
| logic | `adjacent_comparison` | None for the two comparisons |
| core | `finite_60_set` | None in the stated finite range |
| core | `uniform_60_set_of_gap` | The prime interval only |
| core | `uniform_60_of_dusart` | Dusart's Proposition 6.8 only |
| core | `Example.counts` | None for all targets of the specified basis |
| core | `adjacent_45_of_gap` | The prime interval only |
| full | `uniform_60_of_evaluations` | The seven tests only |
| full | `uniform_60`, `number_le_60`, `adjacent_45` | None beyond positivity of m |

Here “remaining mathematical input” means a premise of the declaration.
It does not remove the computational trust described below.

## Proof map

| Paper | Files under formal | Mathematical task |
|---|---|---|
| §§2–3 | `Roots/Roots.lean`, `Params/Points.lean`, `Params/Cover.lean`, `Bridge/WindowCover.lean` | Coefficients, character identities, geometric point set and coverage, including endpoint parity |
| §4 | `Params/Lifts.lean`, `Roots/Carry.lean` | Normal form for a target, lift bounds, carry restriction and the double root |
| §5 | `Geo/Spacing.lean`, `Bridge/Full.lean`, `Geo/Ends.lean`, `Geo/Arcs.lean`, `Geo/TwoEnds.lean`, `Geo/Vertical.lean` | Spacing, full and trimmed windows and vertical estimates |
| §6 | `Roots/Aggregate.lean`, `Roots/OneLift.lean`, `Geo/Formula.lean`, `Geo/Triangle.lean`, `Geo/Intervals.lean`, `Geo/Score.lean`, `Geo/Check.lean` | Combining the roots, monotone endpoint bounds, subdivision and summation |
| §§2–6 | `Projection.lean`, `Bridge/Labels.lean` | Every pair is covered by the lifts, then labels are projected and duplicates removed |
| §7 | [Params](formal/Params/README.md), [Dusart.lean](formal/Dusart.lean) | Bands, interval scans, scaling, finite selection and the implication from the cited prime theorem |
| §8 | [Bridge](formal/Bridge/README.md) | Witness lists, verified histograms, direct folds, long intervals and adjacency of the rows |
| §9.1 | `ProjectedSet.lean`, [Example.lean](formal/Example.lean) | Membership and distinctness of 60 witness pairs, then the reverse inequality by 45 local scores |
| Introduction | `Comparison.lean`, `Applications.lean` | Both neighboring comparisons, the minimum definition, and the consequence for adjacent moduli |

### Exact coordinate conventions

In the geometry code the three coordinates are 48p, 48pg and 48pγ.
The middle coordinate is 24(2V+1). The scaled target is 48Y+24X−2
and the corresponding step H becomes (9p−d)·24(2V+1)−48m.
In the endpoint calculation there is a further factor 12. Coordinates
are integers throughout. A triangle node stores homogeneous vertices.
Positive rescalings do not affect a strict comparison at any vertex.

For the finite witnesses in Section 8 the text table gives the translation
s, while the C++ windows array gives c=s+p. Lean uses a nonnegative shift
congruent to s modulo P=9p². Its digits are larger by two. As
2p·(9p−1)/2 ≡ −p modulo P, adding p in `Bridge/Row.lean` cancels the
change. The stored coefficient inverses are data. The finite correctness
proof only needs the resulting histogram checks.

## Seven numerical checks

[Reduction.lean](formal/Reduction.lean) defines the proposition `Checks`.
The logic scope proves the mathematical implication from its fields, without
discharging them by native evaluation. The endpoint chain for all 167 rows
is verified by `decide +kernel`. The core scope proves `Ruzsa.checks`.

| Fields | Native facts | Independent checks |
|---|---:|---|
| `initial` | 1 | Explicit enumeration for m=1,…,4549 |
| `folds` | 1 | Direct folds for the ten intervals ending at m=36,963 |
| `windows_ok` | 49 | Twelve multi-row batches and 37 one-row batches covering 157 intervals. The C++ code recomputes the ordinary histograms, the centered run and the extremal indices |
| `domainA`, `domainB` | 2 | 275 and 195 triangular leaves, also checked via the independent polygon arrangement |
| `middle`, `prime` | 2 | 87,443 parameter codes and 1,542 primes, decoded and tested again in Python |
| Total | 55 | Each native fact has a separate name in the Lean 4.35.0 audit |

The declarations for the logical implication use only `propext`,
`Classical.choice` and `Quot.sound`. The complete computational proofs
add named facts whose names end in `._native.native_decide.ax_1_1`.
[verify.py](formal/verify.py) compares the reported sets of names with
the expected sets. The Lean compiler, compiled code, C toolchain and
runtime are trusted for these evaluations. This is a computer-assisted
proof with an explicit computational dependency. The statements for
`Example.lower`, `Example.upper`, `Example.attained` and `adjacent_comparison`
use only the standard axioms. For the single target 19,076,647 the proof uses
the lift (12,382, −4,154) and the nearest digit 8. Kernel reduction of
`Example.score_vector` gives 36 + 4 + 16 + 2 + 2 = 60. This calculation
can be reproduced independently in [the local example](checks/example.html).
The stronger statement `Example.counts` for every target of the same
set uses the two geometric decisions. The counts of all labels and
distinct residues come from the enumeration programs.

## Scope of the additional calculations

* [geometry60.py](checks/geometry60.py) uses exact affine endpoint order
  on 3,343 polygons and 208,434 open strips. Boundary cases follow from
  strict inequalities, as proved in Section 6. This implementation does
  not consume the Lean subdivision trees.
* [certificates.py](checks/certificates.py) reads the supplied trees and
  integer tables directly. It shares the indicator formulae with
  `geometry60.py`, but traverses the triangular subdivision separately.
* [verify_windows.py](checks/verify_windows.py) intersects the original
  windows at interior sample points. It is an additional diagnostic only.
* [parameters60.py](checks/parameters60.py) follows the shorter chain in
  the manuscript. The Lean chain is longer because the interface uses
  a weaker prime interval at a higher threshold.
* [bridge60.cpp](checks/bridge60.cpp) and [reproduce.py](checks/reproduce.py)
  check ordinary sums independently of the Lean histogram code. With
  `--lean-tables` the script also compares the stored bounds at each of
  the 60 multiplicities with recomputed extrema for each long row.
* [lattice.cpp](checks/lattice.cpp) enumerates all target residues in 18
  examples, and [witness.py](checks/witness.py) independently constructs
  their sets with rational endpoints and checks the indicated extremal
  targets. These examples are diagnostics. They do not replace the
  proof for arbitrary m.
