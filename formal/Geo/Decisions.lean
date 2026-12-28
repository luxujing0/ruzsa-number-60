import Geo.Check

namespace Ruzsa.Geo

theorem domainA : verifyTen false = true := by native_decide
theorem domainB : verifyTen true = true := by native_decide

theorem domains : ∀ B, verifyTen B = true := by
  intro B
  cases B
  · exact domainA
  · exact domainB

end Ruzsa.Geo
