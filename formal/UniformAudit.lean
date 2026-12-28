import Uniform

-- The analytic imports lower the priority of ZMod.decidableEq.
-- Use the same equality test as in the additive proof when filtering pairs.
attribute [local instance high] ZMod.decidableEq

-- Guard against changes to the equality test chosen for the filter.
example (m : ℕ) : (inferInstance : DecidableEq (ZMod m)) = ZMod.decidableEq m := rfl

#check Ruzsa.uniform_60
#print Ruzsa.uniform_60
#print axioms Ruzsa.Params.primeGap435
#print axioms Ruzsa.uniform_60_of_evaluations
#print axioms Ruzsa.uniform_60
#check Ruzsa.number_le_60
#check Ruzsa.adjacent_45
#print axioms Ruzsa.number_le_60
#print axioms Ruzsa.adjacent_45

/- State the theorem once more, without referring to project predicates. -/
example : ∀ m : Nat, m ≥ 1 → ∃ A : Finset (ZMod m),
    ∀ t : ZMod m, ((A.product A).filter fun z => z.1 + z.2 = t).card ∈
      Set.Icc (1 : Nat) 60 := Ruzsa.uniform_60
