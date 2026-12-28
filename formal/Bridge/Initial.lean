import Bridge.Verify

namespace Ruzsa.Bridge

theorem checked_initial : initialCheck 4549 = true := by native_decide

theorem initial_moduli : ∀ m : Nat, 0 < m → m ≤ 4549 → Ruzsa.Good m :=
  initial_sound _ checked_initial

end Ruzsa.Bridge
