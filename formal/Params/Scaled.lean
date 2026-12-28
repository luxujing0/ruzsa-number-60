import Params.Selection
import Geo.Triangle

/-!
Translation between the integer inequalities in §7 and the homogeneous
window coordinates for the geometry proof. All sizes below are multiplied
by 48p. The evenness of the translated centre makes the 1-unit offset safe.
-/
namespace Ruzsa.Params

def ScaledRow (m p d V : ℤ) (B : Bool) (γ : ℤ) : Prop :=
  let P := 48*p
  let G := 24*(2*V+1)
  let H := (9*p-d)*G - 48*m
  γ % 2 = 0 ∧ Geo.Domain B ⟨P,G,γ⟩ ∧
    12*H = if B then 42*P - 4*G + 24*γ else 6*G - 6*P + 24*γ

theorem fitsZ_iff_scaled {m p d V : ℤ} (hp : 0 < p) :
    FitsZ m p d V ↔ d ≤ 16 ∧ ∃ B γ, ScaledRow m p d V B γ := by
  let j := 2*V+1
  let R := (9*p-d)*j-2*m
  constructor
  · rintro ⟨hd,h|h⟩
    · refine ⟨hd,false,6*(2*R-j+2*p),by omega,?_,?_⟩
      · simp only [Geo.Domain,R,j,Bool.false_eq_true,ite_false]
        ring_nf at h ⊢
        omega
      simp only [R,j,Bool.false_eq_true,ite_false]
      ring
    · refine ⟨hd,true,4*(3*R-21*p+j),by omega,?_,?_⟩
      · simp only [Geo.Domain,R,j,ite_true]
        ring_nf at h ⊢
        omega
      simp only [R,j,ite_true]
      ring
  · rintro ⟨hd,B,γ,h⟩
    refine ⟨hd,?_⟩
    cases B
    · left
      simp only [ScaledRow,Geo.Domain,Bool.false_eq_true,ite_false] at h
      ring_nf at h ⊢
      omega
    · right
      simp only [ScaledRow,Geo.Domain,ite_true] at h
      ring_nf at h ⊢
      omega

theorem Fits.scaled {m p d V : ℕ} (h : Fits m p d V) (hp : 0 < p) :
    d ≤ 16 ∧ ∃ B : Bool, ∃ γ : ℤ, γ % 2 = 0 ∧
      Geo.Domain B ⟨48*(p:ℤ),24*(2*(V:ℤ)+1),γ⟩ ∧
      12*((9*(p:ℤ)-d)*(24*(2*(V:ℤ)+1))-48*m) =
        if B then 42*(48*(p:ℤ))-4*(24*(2*(V:ℤ)+1))+24*γ
        else 6*(24*(2*(V:ℤ)+1))-6*(48*(p:ℤ))+24*γ := by
  obtain ⟨hd,hex⟩ := (fitsZ_iff_scaled (by exact_mod_cast hp : (0:ℤ) < p)).mp h
  exact ⟨by exact_mod_cast hd,hex⟩

theorem select_scaled (checked : Scans) (gap : PrimeGap) (m : ℕ) (hm : 100000000 < m) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, ∃ n d V : ℕ, ∃ B : Bool, ∃ γ : ℤ,
      @LeastNR p n hp ∧ 264 * max 5 n + 4 ≤ p ∧ d ≤ 16 ∧ ScaledRow m p d V B γ := by
  obtain ⟨p,hp,n,d,V,hn,hb,hfit⟩ := select_parameters checked gap m hm
  obtain ⟨hd,B,γ,hg⟩ := hfit.scaled hp.out.pos
  exact ⟨p,hp,n,d,V,B,γ,hn,hb,hd,hg⟩

end Ruzsa.Params

