import Params.Points
import Roots.Aggregate

/-! Section 5 to Section 6. Partition one lift by ordered types and first low
coordinate. On each part the first digit and first scaled ordinate determine
the whole ordered pair, so the geometric vertical bound applies. -/
namespace Ruzsa
open Params Geo

variable {p n : ℕ} [Fact p.Prime]

noncomputable def atLift (A : Coeffs p n) (b : ZMod p) (V J X Y : ℤ) : Finset (Pt × Pt) :=
  ((pts A b V J) ×ˢ (pts A b V J)).filter
    (fun ab => ab.1.2.1+ab.2.2.1 = X ∧ ab.1.2.2+ab.2.2.2 = Y)

namespace Lift

def typed (S : Finset (Pt × Pt)) (i j : Fin 4) : Finset (Pt × Pt) :=
  S.filter (fun ab => (ab.1.1,ab.2.1) = (i,j))

theorem card_typed (S : Finset (Pt × Pt)) :
    S.card = ∑ i, ∑ j, (typed S i j).card := by
  have he := Finset.card_eq_sum_card_fiberwise (s := S)
    (t := (Finset.univ : Finset (Fin 4 × Fin 4)))
    (f := fun ab => (ab.1.1,ab.2.1)) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_prod_type] at he
  exact he

variable {A : Coeffs p n} {b : ZMod p} {V J X Y : ℤ} {i j : Fin 4}

theorem typed_mem {w v : Pt} :
    (w,v) ∈ typed (atLift A b V J X Y) i j ↔
    (w ∈ pts A b V J ∧ v ∈ pts A b V J) ∧
    (w.2.1 + v.2.1 = X ∧ w.2.2 + v.2.2 = Y) ∧ (w.1 = i ∧ v.1 = j) := by
  simp only [typed,atLift,Finset.mem_filter,Finset.mem_product,Prod.mk.injEq,and_assoc]

theorem typed_symm (A : Coeffs p n) (b : ZMod p) (V J X Y : ℤ) (i j : Fin 4) :
    (typed (atLift A b V J X Y) i j).card = (typed (atLift A b V J X Y) j i).card := by
  apply Finset.card_equiv (Equiv.prodComm _ _)
  rintro ⟨w,v⟩
  change ((w,v) ∈ _) ↔ ((v,w) ∈ _)
  rw [typed_mem, typed_mem, add_comm v.2.1, add_comm v.2.2]
  tauto

def label (x : ZMod p) (i : Fin 4) (J : ℤ) (ab : Pt × Pt) : ℤ × ℤ :=
  ((ab.1.2.1 - x.val)/(p:ℤ), 48*ab.1.2.2 + 24*ab.1.2.1 - 1 - (i.val:ℤ)*J)

def fiber (S : Finset (Pt × Pt)) (x : ZMod p) : Finset (Pt × Pt) :=
  S.filter (fun ab => (ab.1.2.1 : ZMod p) = x)

theorem fiber_mem {w v : Pt} {x : ZMod p} :
    (w,v) ∈ fiber (typed (atLift A b V J X Y) i j) x ↔
    ((w ∈ pts A b V J ∧ v ∈ pts A b V J) ∧
      (w.2.1 + v.2.1 = X ∧ w.2.2 + v.2.2 = Y) ∧ (w.1 = i ∧ v.1 = j)) ∧
      (w.2.1 : ZMod p) = x := by
  rw [fiber, Finset.mem_filter, typed_mem]

theorem label_digit (x : ZMod p) (i : Fin 4) (J : ℤ) (w v : Pt) (e : ℤ)
    (he : w.2.1 = (x.val : ℤ) + (p:ℤ)*e) : (label x i J (w,v)).1 = e := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [label,he,add_sub_cancel_left,Int.mul_ediv_cancel_left _ hp]

theorem label_injective (A : Coeffs p n) (b : ZMod p) (V J X Y : ℤ) (i j : Fin 4)
    (x : ZMod p) :
    Set.InjOn (label x i J) (fiber (typed (atLift A b V J X Y) i j) x) := by
  rintro ⟨w,v⟩ hw ⟨w',v'⟩ hw' he
  obtain ⟨⟨⟨hm,_⟩,⟨hx,hy⟩,hi,hj⟩,hr⟩ := fiber_mem.mp hw
  obtain ⟨⟨⟨hm',_⟩,⟨hx',hy'⟩,hi',hj'⟩,hr'⟩ := fiber_mem.mp hw'
  obtain ⟨e,_,hex,_,_⟩ := pts_valid hm
  obtain ⟨e',_,hex',_,_⟩ := pts_valid hm'
  rw [hr] at hex
  rw [hr'] at hex'
  have e₁ := congrArg Prod.fst he
  rw [label_digit _ _ _ _ _ _ hex, label_digit _ _ _ _ _ _ hex'] at e₁
  have e₂ := congrArg Prod.snd he
  simp only [label] at e₂
  rw [e₁] at hex
  exact Prod.ext (Prod.ext (hi.trans hi'.symm) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    (Prod.ext (hj.trans hj'.symm) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

theorem second_low {s u : ℤ} (hX : X = ((s : ZMod p).val:ℤ)+(p:ℤ)*u)
    {w v : Pt} (hr : w.2.1 + v.2.1 = X) :
    (v.2.1 : ZMod p) = (s:ZMod p) - (w.2.1 : ZMod p) := by
  have he := congrArg (fun k : ℤ => (k : ZMod p)) (hr.trans hX)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero] at he
  exact eq_sub_of_add_eq' he

theorem first_root {s u : ℤ} (hX : X = ((s : ZMod p).val:ℤ)+(p:ℤ)*u)
    {w v : Pt} (hm : (w,v) ∈ typed (atLift A b V J X Y) i j) :
    (w.2.1 : ZMod p) ∈ solns A b s Y i j := by
  obtain ⟨⟨hw,hv⟩,⟨hx,hy⟩,hi,hj⟩ := typed_mem.mp hm
  obtain ⟨_,_,_,ew,_⟩ := pts_valid hw
  obtain ⟨_,_,_,ev,_⟩ := pts_valid hv
  rw [hi] at ew
  rw [hj, second_low hX hx] at ev
  have he := congrArg (fun k : ℤ => (k : ZMod p)) hy
  simp only [Int.cast_add, ew, ev] at he
  simp only [solns,Set.mem_toFinset,Set.mem_ofPred_eq]
  exact he

end Lift
end Ruzsa


namespace Ruzsa
open Params Geo
variable {p n : ℕ} [Fact p.Prime]
namespace Lift
variable {A : Coeffs p n} {b : ZMod p} {V J X Y : ℤ} {i j : Fin 4}

theorem digit_sum {s u : ℤ} (hX : X = ((s : ZMod p).val:ℤ)+(p:ℤ)*u)
    {w v : Pt} (hx : w.2.1 + v.2.1 = X) {x : ZMod p} {e f : ℤ}
    (he : w.2.1 = (x.val:ℤ) + (p:ℤ)*e)
    (hf : v.2.1 = (((s:ZMod p)-x).val:ℤ) + (p:ℤ)*f) :
    u - carry s x - e = f := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  linear_combination (norm := ring) -hx - hX + he + hf + carry_eq s x

theorem phase {w : Pt} {x : ZMod p} {e : ℤ}
    (he : w.2.1 = (x.val:ℤ) + (p:ℤ)*e)
    (hy : (w.2.2 : ZMod p) = curve A b i x) (J : ℤ) :
    ∃ k : ℤ, 48*w.2.2 + 24*w.2.1 - 1 - (i.val:ℤ)*J =
      (48*((curve A b i x).val:ℤ) + 24*x.val - 1 - (i.val:ℤ)*J) +
        (48*(p:ℤ))/2 * e + 48*(p:ℤ)*k := by
  have hcast : (((curve A b i x).val : ℤ) : ZMod p) = (w.2.2 : ZMod p) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hy]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  refine ⟨k,?_⟩
  rw [he, show 48*(p:ℤ)/2 = 24*p by omega]
  linear_combination 48 * hk

theorem fiber_bound {B : Bool} {s u : ℤ}
    (hX : X = ((s : ZMod p).val:ℤ)+(p:ℤ)*u)
    (hv : VerticalBound B (48*p) (24*(2*V+1))) (hij : i ≤ j) (x : ZMod p) :
    (fiber (typed (atLift A b V J X Y) i j) x).card ≤
      vertical B (48*p) (24*(2*V+1)) i.val j.val (mult i.val j.val (u-carry s x))
        (height X Y - ((i.val:ℤ)+j.val)*J) := by
  rw [← Finset.card_image_of_injOn (label_injective A b V J X Y i j x)]
  apply hv i.val j.val hij (by omega) _ _ (48*((curve A b i x).val:ℤ) + 24*x.val - 1 - (i.val:ℤ)*J)
  intro z hz
  obtain ⟨⟨w,v⟩,hmem,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨⟨hw,hw'⟩,⟨hx,hy⟩,hi,hj⟩,hr⟩ := fiber_mem.mp hmem
  obtain ⟨e,he,hex,hey,hwin⟩ := pts_valid hw
  obtain ⟨f,hf,hfx,_,hwin'⟩ := pts_valid hw'
  rw [hi] at he hey hwin
  rw [hj] at hf hwin'
  rw [hr] at hex hey
  rw [second_low hX hx,hr] at hfx
  rw [label_digit _ _ _ _ _ _ hex]
  refine ⟨?_,phase hex hey J,hwin,?_⟩
  · rw [choices, List.mem_filter, decide_eq_true_eq, digit_sum hX hx hex hfx]
    exact ⟨he,hf⟩
  · have hcoord : height X Y - ((i.val:ℤ)+j.val)*J - (label x i J (w,v)).2 =
        48*v.2.2+24*v.2.1-1-(j.val:ℤ)*J := by
      simp only [height,label,← hx,← hy]
      ring
    rw [hcoord]
    exact hwin'

end Lift

/-- Bound the full labelled multiplicity of a lift by its geometric score. -/
theorem atLift_bound (A : Coeffs p n) (b : ZMod p) (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p))
    (B : Bool) (V J X Y s u : ℤ) (hs : -(p:ℤ) < s ∧ s < p)
    (hX : X = ((s : ZMod p).val:ℤ)+(p:ℤ)*u)
    (hv : VerticalBound B (48*p) (24*(2*V+1))) :
    (atLift A b V J X Y).card ≤
      agg (scoreAt B (48*p) (24*(2*V+1)) J (height X Y) u (mode s)) := by
  rw [Lift.card_typed]
  refine per_lift A b Y s hp hb hs B (48*p) (24*(2*V+1)) J (height X Y) u
    (fun i j => (Lift.typed (atLift A b V J X Y) i j).card)
    (Lift.typed_symm A b V J X Y) ?_
  intro i j hij
  have hroot : ∀ ab ∈ Lift.typed (atLift A b V J X Y) i j,
      (ab.1.2.1 : ZMod p) ∈ solns A b s Y i j := by
    rintro ⟨w,v⟩ hw
    exact Lift.first_root hX hw
  have hparts := Finset.card_eq_sum_card_fiberwise
    (s := Lift.typed (atLift A b V J X Y) i j)
    (t := solns A b s Y i j)
    (f := fun ab : Pt × Pt => (ab.1.2.1 : ZMod p)) hroot
  rw [hparts]
  apply Finset.sum_le_sum
  intro x _
  exact Lift.fiber_bound (A := A) (b := b) (J := J) (Y := Y) hX hv hij x

end Ruzsa

