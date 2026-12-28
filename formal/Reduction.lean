import Projection
import Bridge.Verify
import Standard

/-!
# A separation between derivations and finite evaluations

The imports of this file need no native decisions. The main statements in
standard notation expose seven finite tests and, for the infinite tail,
a theorem on primes. The tests involve only given integers and finite lists.
The adjacency of all 167 rows is proved by kernel reduction in Bridge.Verify.
-/
namespace Ruzsa
open Params Bridge

structure Checks : Prop where
  initial : initialCheck 4549 = true
  folds : foldRows.all Row.check = true
  windows_ok : windows.all Row.check = true
  domainA : Geo.verifyTen false = true
  domainB : Geo.verifyTen true = true
  middle : 457429345 ≤ scan middleInterval 100000000 middleCodes
  prime : 11194859520000000000 ≤ scan primeInterval 457429345 primeCodes

theorem Checks.domains (c : Checks) : ∀ B, Geo.verifyTen B = true := by
  intro B
  cases B
  · exact c.domainA
  · exact c.domainB

theorem Checks.scans (c : Checks) : Scans := ⟨c.middle, c.prime⟩

theorem Checks.finite (c : Checks) (m : ℕ) (hm : 0 < m) (hu : m ≤ 11194859520000000000) :
    Good m := by
  rcases le_or_gt m 100000000 with h|h
  · exact all_of_checks c.initial c.folds c.windows_ok m hm h
  exact good_of_geometry c.domains hm (finite_geometry c.scans m h hu)

theorem Checks.uniform (c : Checks) (gap : PrimeGap) (m : ℕ) (hm : 0 < m) : Good m := by
  rcases le_total m 11194859520000000000 with h|h
  · exact c.finite m hm h
  exact good_of_geometry c.domains hm (tail_geometry gap m h)

theorem finite_60_of_checks (c : Checks) (m : ℕ) (hm : 0 < m)
    (hu : m ≤ 11194859520000000000) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  Good.to_finset hm (c.finite m hm hu)

theorem uniform_60_of_checks (c : Checks) (gap : PrimeGap) (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  Good.to_finset hm (c.uniform gap m hm)

end Ruzsa
