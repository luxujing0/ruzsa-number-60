import Params.Lifts
import Roots.Roots
import Geo.Window
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
# The finite labelled point set

A point is a type and two integer coordinates. The box in `pts` only
makes finiteness explicit. The equivalence `mem_pts` proves the box
discards no point satisfying the window and arithmetic predicates.
-/
namespace Ruzsa.Params

abbrev Pt := Fin 4 × ℤ × ℤ

variable {p n : ℕ} [Fact p.Prime]

def curve (A : Coeffs p n) (b : ZMod p) (i : Fin 4) (x : ZMod p) : ZMod p :=
  (x-b*i.val)^2 / (A.a i : ZMod p)

def valid (A : Coeffs p n) (b : ZMod p) (V J : ℤ) (w : Pt) : Prop :=
  ∃ e : ℤ, e ∈ Geo.digits w.1.val ∧
    w.2.1 = (((w.2.1 : ZMod p).val : ℤ)) + (p:ℤ)*e ∧
    (w.2.2 : ZMod p) = curve A b w.1 (w.2.1 : ZMod p) ∧
    Geo.win (48*(p:ℤ)) (24*(2*V+1)) w.1.val (48*w.2.2+24*w.2.1-1-(w.1.val:ℤ)*J)

noncomputable def pts (A : Coeffs p n) (b : ZMod p) (V J : ℤ) : Finset Pt := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).product
    ((Finset.Ico 0 (16*(p:ℤ))).product (Finset.Icc (-20*(p:ℤ)) (20*(p:ℤ))))).filter
      (valid A b V J)

def proj (V : ℤ) (w : Pt) : ℤ := w.2.2 - V*w.2.1

variable {m d V J : ℤ} {B : Bool} {A : Coeffs p n} {b : ZMod p} {w v : Pt}

open scoped Classical

theorem pts_valid (hw : w ∈ pts A b V J) : valid A b V J w :=
  (Finset.mem_filter.mp hw).2

theorem pts_x (hw : w ∈ pts A b V J) : 0 ≤ w.2.1 ∧ w.2.1 < 16*(p:ℤ) :=
  Finset.mem_Ico.mp (Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2).1

theorem valid.x_bounds (hw : valid A b V J w) : 0 ≤ w.2.1 ∧ w.2.1 < 16*(p:ℤ) := by
  obtain ⟨e,he,hex,-,-⟩ := hw
  have hd : 0 ≤ e ∧ e ≤ 15 := by
    generalize w.1 = i at he
    fin_cases i <;> simp [Geo.digits] at he <;> omega
  have hp : 0 ≤ (p:ℤ) := by omega
  have hn := ZMod.val_lt (w.2.1 : ZMod p)
  have h₀ := mul_nonneg hp hd.1
  have h₁ := mul_le_mul_of_nonneg_left hd.2 hp
  omega

theorem valid.height_bounds (geo : Geometry p m d V J B) (hw : valid A b V J w) :
    -2*(48*(p:ℤ)) < 48*w.2.2+24*w.2.1-1 ∧
      2*(48*w.2.2+24*w.2.1-1) < 13*(48*(p:ℤ)) := by
  obtain ⟨_,_,_,_,hwin⟩ := hw
  have hw' := Geo.abs_win geo.dom hwin
  have hj := geo.dom.j_bounds
  dsimp only at hw' hj
  have hp := geo.hp
  have hj₀ : 0 ≤ J := by omega
  have h₁ := mul_le_mul_of_nonneg_right (show (w.1.val:ℤ) ≤ 3 by omega) hj₀
  have h₀ := mul_nonneg (show 0 ≤ (w.1.val:ℤ) by omega) hj₀
  omega

theorem mem_pts (geo : Geometry p m d V J B) :
    w ∈ pts A b V J ↔ valid A b V J w := by
  refine ⟨pts_valid,fun hw => Finset.mem_filter.mpr ⟨?_,hw⟩⟩
  have hx := hw.x_bounds
  have hy := hw.height_bounds geo
  have hp := geo.hp
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr hx, Finset.mem_Icc.mpr (by omega)⟩⟩

theorem pts_height (geo : Geometry p m d V J B) (hw : w ∈ pts A b V J)
    (hv : v ∈ pts A b V J) :
    -4*(48*(p:ℤ)) < height (w.2.1+v.2.1) (w.2.2+v.2.2) ∧
      height (w.2.1+v.2.1) (w.2.2+v.2.2) < 13*(48*(p:ℤ)) := by
  have h₁ := (pts_valid hw).height_bounds geo
  have h₂ := (pts_valid hv).height_bounds geo
  unfold height
  omega

end Ruzsa.Params

