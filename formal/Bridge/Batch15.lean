import Bridge.Leaf150
import Bridge.Leaf151
import Bridge.Leaf152
import Bridge.Leaf153
import Bridge.Leaf154
import Bridge.Leaf155
import Bridge.Leaf156

namespace Ruzsa.Bridge

theorem verified15 : rows15.all Row.check = true := by
  have splitRows : rows15 =
      ((rows15.drop 0).take 1) ++
      ((rows15.drop 1).take 1) ++
      ((rows15.drop 2).take 1) ++
      ((rows15.drop 3).take 1) ++
      ((rows15.drop 4).take 1) ++
      ((rows15.drop 5).take 1) ++
      ((rows15.drop 6).take 1) := by rfl
  rw [splitRows]
  simp only [List.all_append, checked150, checked151, checked152, checked153, checked154, checked155, checked156, Bool.and_self]

end Ruzsa.Bridge
