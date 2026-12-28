import Bridge.Leaf130
import Bridge.Leaf131
import Bridge.Leaf132
import Bridge.Leaf133
import Bridge.Leaf134
import Bridge.Leaf135
import Bridge.Leaf136
import Bridge.Leaf137
import Bridge.Leaf138
import Bridge.Leaf139

namespace Ruzsa.Bridge

theorem verified13 : rows13.all Row.check = true := by
  have splitRows : rows13 =
      ((rows13.drop 0).take 1) ++
      ((rows13.drop 1).take 1) ++
      ((rows13.drop 2).take 1) ++
      ((rows13.drop 3).take 1) ++
      ((rows13.drop 4).take 1) ++
      ((rows13.drop 5).take 1) ++
      ((rows13.drop 6).take 1) ++
      ((rows13.drop 7).take 1) ++
      ((rows13.drop 8).take 1) ++
      ((rows13.drop 9).take 1) := by rfl
  rw [splitRows]
  simp only [List.all_append, checked130, checked131, checked132, checked133, checked134, checked135, checked136, checked137, checked138, checked139, Bool.and_self]

end Ruzsa.Bridge
