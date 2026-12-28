import Reduction
import Bridge.Complete
import Geo.Decisions
import Params.Decisions

/-!
# Ordered Ruzsa numbers in finite cyclic groups

We discharge the seven finite checks of Reduction.lean. The prime
interval is an explicit hypothesis in this file. Uniform.lean supplies it.
-/
namespace Ruzsa
open Params

theorem checks : Checks where
  initial := Bridge.checked_initial
  folds := Bridge.checked_folds
  windows_ok := Bridge.checked_windows
  domainA := Geo.domainA
  domainB := Geo.domainB
  middle := Params.middle_check
  prime := Params.prime_check

theorem finite_60 (m : ℕ) (hm : 0 < m) (hu : m ≤ 11194859520000000000) : Good m :=
  checks.finite m hm hu

theorem uniform_60_of_gap (gap : PrimeGap) (m : ℕ) (hm : 0 < m) : Good m :=
  checks.uniform gap m hm

theorem uniform_60_of_short_intervals
    (short : ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 1000*p ≤ 1001*x) :
    ∀ m : ℕ, 0 < m → Good m :=
  uniform_60_of_gap (gap_of_short_intervals short)

theorem uniform_60_of_cubes
    (cubes : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n^3 < p ∧ p < (n+1)^3) :
    ∀ m : ℕ, 0 < m → Good m :=
  uniform_60_of_gap (gap_of_cubes cubes)

/-- The statement in the notation of the paper, for an explicit finite range. -/
theorem finite_60_set (m : ℕ) (hm : 0 < m) (hu : m ≤ 11194859520000000000) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  Good.to_finset hm (finite_60 m hm hu)

/-- The only analytic input in this reduction is the displayed PrimeGap proposition. -/
theorem uniform_60_set_of_gap (gap : PrimeGap) (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  Good.to_finset hm (uniform_60_of_gap gap m hm)

end Ruzsa

