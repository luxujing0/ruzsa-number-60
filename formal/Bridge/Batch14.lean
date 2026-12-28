import Bridge.Leaf140
import Bridge.Leaf141
import Bridge.Leaf142
import Bridge.Leaf143
import Bridge.Leaf144
import Bridge.Leaf145
import Bridge.Leaf146
import Bridge.Leaf147
import Bridge.Leaf148
import Bridge.Leaf149

namespace Ruzsa.Bridge

theorem verified14 : rows14.all Row.check = true := by
  have splitRows : rows14 =
      ((rows14.drop 0).take 1) ++
      ((rows14.drop 1).take 1) ++
      ((rows14.drop 2).take 1) ++
      ((rows14.drop 3).take 1) ++
      ((rows14.drop 4).take 1) ++
      ((rows14.drop 5).take 1) ++
      ((rows14.drop 6).take 1) ++
      ((rows14.drop 7).take 1) ++
      ((rows14.drop 8).take 1) ++
      ((rows14.drop 9).take 1) := by rfl
  rw [splitRows]
  simp only [List.all_append, checked140, checked141, checked142, checked143, checked144, checked145, checked146, checked147, checked148, checked149, Bool.and_self]

end Ruzsa.Bridge
