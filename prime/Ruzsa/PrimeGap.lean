import Ruzsa.RayAnalytic
import SchoenfeldRH.LargeRH
import Main

/-!
# Discharging the prime-interval input

The two upstream proofs are separate from the short-interval argument.
`riemannHypothesis` is a root-level declaration in module `Main` of the compact GRH
repository. The conditional Schoenfeld estimate is from SchoenfeldRH.
-/
namespace Ruzsa.Params

theorem primeGap435 :
    ∀ x : ℕ, 512000000 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 10000*p ≤ 10076*x :=
  interval_from_schoenfeld (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis)

end Ruzsa.Params

#print axioms Ruzsa.Params.primeGap435

