import Geo.Formula
import Geo.Trees
namespace Ruzsa.Geo

def verifyOne (B : Bool) (e : ℕ) : Bool := check B (rowsFor B e) (trees B e)

def verifyTen (B : Bool) : Bool := (List.range 10).all (verifyOne B)

/-- The numerical geometry estimate of Section 6, including every boundary. -/
theorem geometry (verified : ∀ B, verifyTen B = true) {B x T H} (hx : Domain B x) (ht : 0 ≤ T) (ht' : T < x.g)
    (hh : 12*H = hstep B x) (e : ℕ) (he : e ≤ 9)
    (d r : ℤ) (hd : 0 ≤ d) (hb : d ≤ 16) :
    (keys.map (liftBound B e x T H d r)).sum ≤ 60 := by
  have hv : verifyTen B = true := verified B
  have hc : verifyOne B e = true :=
    List.all_eq_true.mp hv e (List.mem_range.mpr (by omega))
  exact geometry_of_check (tr:=trees B e) hc hx ht ht' hh d r hd hb

end Ruzsa.Geo

