# Lattice parameters, lifts and coverage

These files use Lean 4.35.0 and Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Module names are relative to
the directory containing `Params/`, `Geo/`, `Bridge/` and `Roots/`.

## What is proved

* `Params.Arithmetic` converts the prime-size band in Section 7 to row A in the
  parameter table. The proof uses two subintervals for the unperturbed
  slope, [4.670, 4.680] and [4.680, 4.745]. The upper endpoints after
  perturbation are bounded by 4.684 and 4.749. Two chains of six and eight
  explicit translated intervals suffice for the circle cover.
* `Params.Finite` verifies both endpoints of every interval used to extend
  an initial segment. The coverage lemma does not require the candidate
  list to be sorted. A failed candidate leaves the verified endpoint
  unchanged. There are 87,443 candidate codes in `Middle.txt` and 1,542
  candidate primes in `Primes.txt`. The checked endpoints are 457,432,496
  and 11,254,161,847,105,852,586.
* `Params.Ray` proves that either of two explicit hypotheses implies the
  required prime gap. One is an integer consequence of Dusart's short
  interval theorem. The other asserts that each interval between the
  cubes of consecutive positive integers contains a prime. Neither
  external theorem is asserted as a Lean axiom. The hypothesis remains
  visible in the type of the corresponding theorem.
* `Params.Selection` uses Euler's criterion and the least nonresidue bound
  from `Roots.Roots`. For every integer modulus from 100,000,001 through
  11,194,859,520,000,000,000 the selection theorem takes only the two scan checks, with no
  prime-interval hypothesis. The tail starting at the latter endpoint uses the
  stated gap hypothesis. This endpoint equals 9 × 4.745 × (800³)².
* `Params.Scaled` proves the equivalence of the integer parameter test and
  the two scaled geometric domains. `Params.Lifts` proves coverage-lift
  existence, the normalized lift, nearest horizontal digit and all
  required bounds on the two lattice indices. `Params.Combined` joins
  these interfaces.
* `Params.Points` proves that restricting the labelled point set to a
  finite box discards no valid point. `Params.Cover` proves coverage of
  every residue for each admissible geometry and coefficient progression.
  Its conclusion gives two labelled points whose projected sum is the
  prescribed class. The upper bound on the representation count is a
  separate argument.

## Verification and trust

After building the prerequisite modules `Geo.Score`, `Geo.Window`,
`Roots.Roots` and `Bridge.WindowCover`, check the local modules in this order.

    Arithmetic Ray Finite Decisions Selection Scaled Lifts Combined Points Cover Audit

For each name N, use `lean -o Params/N.olean Params/N.lean` with the
project's Lean search path. The last module prints the hypotheses,
axiom dependencies and computed endpoints. The two integer scans are evaluated in
`Params.Decisions` with
`native_decide`, generating two named computational facts. The logic in
`Params.Finite` takes the two inequalities as explicit arguments. The symbolic tail, both lift
theorems and `coverage` use
only the standard axioms listed by `#print axioms`.

`Generate.py` is optional. Running it rewrites the two candidate lists
deterministically using only the Python standard library. Lean rechecks
the mathematical conditions on the supplied integers. Correctness of the
search algorithm is not a premise of the coverage or selection theorems.
