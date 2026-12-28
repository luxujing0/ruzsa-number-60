import Bridge.Data

namespace Ruzsa.Bridge

theorem checked127 : ((rows12.drop 7).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
