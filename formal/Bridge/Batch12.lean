import Bridge.Leaf120
import Bridge.Leaf121
import Bridge.Leaf122
import Bridge.Leaf123
import Bridge.Leaf124
import Bridge.Leaf125
import Bridge.Leaf126
import Bridge.Leaf127
import Bridge.Leaf128
import Bridge.Leaf129

namespace Ruzsa.Bridge

theorem verified12 : rows12.all Row.check = true := by
  have splitRows : rows12 =
      ((rows12.drop 0).take 1) ++
      ((rows12.drop 1).take 1) ++
      ((rows12.drop 2).take 1) ++
      ((rows12.drop 3).take 1) ++
      ((rows12.drop 4).take 1) ++
      ((rows12.drop 5).take 1) ++
      ((rows12.drop 6).take 1) ++
      ((rows12.drop 7).take 1) ++
      ((rows12.drop 8).take 1) ++
      ((rows12.drop 9).take 1) := by rfl
  rw [splitRows]
  simp only [List.all_append, checked120, checked121, checked122, checked123, checked124, checked125, checked126, checked127, checked128, checked129, Bool.and_self]

end Ruzsa.Bridge
