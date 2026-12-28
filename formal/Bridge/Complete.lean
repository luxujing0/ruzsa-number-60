import Bridge.Small
import Bridge.Batch00
import Bridge.Batch01
import Bridge.Batch02
import Bridge.Batch03
import Bridge.Batch04
import Bridge.Batch05
import Bridge.Batch06
import Bridge.Batch07
import Bridge.Batch08
import Bridge.Batch09
import Bridge.Batch10
import Bridge.Batch11
import Bridge.Batch12
import Bridge.Batch13
import Bridge.Batch14
import Bridge.Batch15

namespace Ruzsa.Bridge

theorem checked_windows : windows.all Row.check = true := by
  simp only [windows, List.all_append,
    verified00, verified01, verified02, verified03, verified04, verified05, verified06, verified07, verified08, verified09, verified10, verified11, verified12, verified13, verified14, verified15, Bool.and_self]

/-- Finite part of the theorem, using the recorded native computations. -/
theorem section_eight : ∀ m : Nat, 0 < m → m ≤ 100000000 → Ruzsa.Good m :=
  all_of_checks checked_initial checked_folds checked_windows

end Ruzsa.Bridge
