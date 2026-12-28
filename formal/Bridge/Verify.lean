import Bridge.Data

namespace Ruzsa.Bridge

theorem through (n : Nat) (r : List Row)
    (h0 : initialCheck 4549 = true)
    (h1 : chain 4550 n r = true)
    (h2 : r.all Row.check = true) :
    ∀ m : Nat, 0 < m → m ≤ n → Ruzsa.Good m := by
  intro m hm hu
  by_cases h : m ≤ 4549
  · exact initial_sound _ h0 m hm h
  · exact chain_sound _ _ _ h1 h2 m hm (by omega) hu

def allRows := foldRows ++ windows

/-- Every row's bounds are explicit. This check inspects only endpoints. -/
theorem covers : chain 4550 100000000 allRows = true := by decide +kernel

/-- The exact remaining closed computations for Section 8. -/
theorem all_of_checks (base : initialCheck 4549 = true)
    (small : foldRows.all Row.check = true)
    (large : windows.all Row.check = true) :
    ∀ m : Nat, 0 < m → m ≤ 100000000 → Ruzsa.Good m := by
  apply through _ _ base covers
  simp only [allRows, List.all_append, small, large, Bool.and_self]

end Ruzsa.Bridge
