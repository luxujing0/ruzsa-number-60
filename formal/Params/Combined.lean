import Params.Scaled
import Params.Lifts

namespace Ruzsa.Params

/-- Parameters at the input of the coverage and counting arguments. -/
def HasGeometry (m : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : Fact p.Prime, ∃ n d V : ℕ, ∃ B : Bool, ∃ J : ℤ,
    @LeastNR p n hp ∧ 264 * max 5 n + 4 ≤ p ∧ J % 2 = 0 ∧
      Geometry p m d V J B

theorem Selected.geometry {m : ℕ} (h : Selected m) (hm : 0 < m) :
    HasGeometry m := by
  obtain ⟨p,hp,n,d,V,hn,hb,hfit⟩ := h
  obtain ⟨hd,B,J,hj,hdom,he⟩ := hfit.scaled hp.out.pos
  exact ⟨p,hp,n,d,V,B,J,hn,hb,hj,by
    exact ⟨by omega,by omega,by omega,by omega,hdom,he⟩⟩

theorem select_geometry (checked : Scans) (gap : PrimeGap) (m : ℕ) (hm : 100000000 < m) :
    HasGeometry m :=
  (select_parameters checked gap m hm).geometry (by omega)

theorem finite_geometry (checked : Scans) (m : ℕ) (hm : 100000000 < m) (hu : m ≤ 11194859520000000000) :
    HasGeometry m :=
  (select_finite checked m hm hu).geometry (by omega)

theorem tail_geometry (gap : PrimeGap) (m : ℕ) (hm : 11194859520000000000 ≤ m) :
    HasGeometry m :=
  (select_tail gap m hm).geometry (by omega)

end Ruzsa.Params

