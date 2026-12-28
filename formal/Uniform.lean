import Applications
import UniformLogic

-- The analytic imports lower the priority of ZMod.decidableEq.
-- Use the same equality test as in the additive proof when filtering pairs.
attribute [local instance high] ZMod.decidableEq

/-!
# Uniform upper bound on cyclic Ruzsa numbers

All prime-distribution input is discharged in Ruzsa.PrimeGap.
The only additional trust beyond the Lean foundations is native evaluation
of the finite certificates. The accompanying audit lists those calls.
-/
namespace Ruzsa

theorem uniform_60 (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  uniform_60_of_evaluations checks m hm

theorem number_le_60 (m : ℕ) (hm : 0 < m) : number m ≤ 60 :=
  number_le_of_feasible (uniform_60 m hm)

theorem adjacent_45 (m : ℕ) (hm : 0 < m) :
    |(number (m+1) : ℤ) - number m| ≤ 45 :=
  adjacent_of_uniform uniform_60 m hm

end Ruzsa
