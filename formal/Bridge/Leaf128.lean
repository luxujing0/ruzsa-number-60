import Bridge.Data

namespace Ruzsa.Bridge

theorem checked128 : ((rows12.drop 8).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
