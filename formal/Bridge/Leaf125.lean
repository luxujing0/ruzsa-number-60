import Bridge.Data

namespace Ruzsa.Bridge

theorem checked125 : ((rows12.drop 5).take 1).all Row.check = true := by native_decide

end Ruzsa.Bridge
