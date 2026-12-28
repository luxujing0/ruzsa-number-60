import Bridge.Data

namespace Ruzsa.Bridge

theorem checked121 : ((rows12.drop 1).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
