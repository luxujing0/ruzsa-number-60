import Bridge.Data

namespace Ruzsa.Bridge

theorem checked123 : ((rows12.drop 3).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
