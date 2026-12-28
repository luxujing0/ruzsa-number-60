import Reduction
import Ruzsa.PrimeGap

-- The analytic imports lower the priority of ZMod.decidableEq.
-- Use the same equality test as in the additive proof when filtering pairs.
attribute [local instance high] ZMod.decidableEq

/-!
The analytic theorem here discharges the prime input before any of the
seven closed calculations are used. The axiom report for this implication
should list exactly the three standard Lean axioms.
-/
namespace Ruzsa

theorem uniform_60_of_evaluations (c : Checks) (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  uniform_60_of_checks c Params.primeGap435 m hm

end Ruzsa
