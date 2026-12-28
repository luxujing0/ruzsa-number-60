import Params.Finite

namespace Ruzsa.Params

theorem middle_check : 457429345 ≤ scan middleInterval 100000000 middleCodes := by
  native_decide

theorem prime_check : 11194859520000000000 ≤ scan primeInterval 457429345 primeCodes := by
  native_decide

theorem scans : Scans := ⟨middle_check, prime_check⟩

end Ruzsa.Params
