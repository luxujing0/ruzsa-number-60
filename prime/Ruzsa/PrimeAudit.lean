import Ruzsa.PrimeGap

-- Independent check of the exact natural-number statement exported to the construction.
example (x : ℕ) (hx : 512000000 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ 10000 * p ≤ 10076 * x :=
  Ruzsa.Params.primeGap435 x hx

#print axioms riemannHypothesis
#print axioms SchoenfeldRH.schoenfeld_large_of_RH
#print axioms Ruzsa.Params.interval_from_schoenfeld
#print axioms Ruzsa.Params.primeGap435

