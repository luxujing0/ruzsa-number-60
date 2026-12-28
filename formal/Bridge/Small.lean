import Bridge.Initial

namespace Ruzsa.Bridge

theorem checked_folds : foldRows.all Row.check = true := by native_decide

theorem small_moduli : ∀ m : Nat, 0 < m → m ≤ 36963 → Ruzsa.Good m :=
  through _ _ checked_initial (by decide +kernel) checked_folds

end Ruzsa.Bridge
