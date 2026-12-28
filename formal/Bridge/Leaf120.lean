import Bridge.Data

namespace Ruzsa.Bridge

theorem checked120 : ((rows12.drop 0).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
