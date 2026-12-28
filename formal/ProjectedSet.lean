import Projection
import Mathlib.Data.ZMod.Basic

/-! Read off the set in Section 2 directly from the labelled points. -/
namespace Ruzsa
open Params
variable {p n m : ℕ} [Fact p.Prime] {d V J : ℤ} {B : Bool}

noncomputable def projected (A : Coeffs p n) (b : ZMod p) (V J : ℤ) (m : ℕ) :
    Finset (ZMod m) :=
  (pts A b V J).image (fun w => (proj V w : ZMod m))

theorem valid_mem_projected {A : Coeffs p n} {b : ZMod p} {w : Pt}
    (geo : Geometry p m d V J B) (hw : valid A b V J w) :
    (proj V w : ZMod m) ∈ projected A b V J m :=
  Finset.mem_image_of_mem (fun v => (proj V v : ZMod m)) ((mem_pts geo).mpr hw)

theorem projected_counts_at (geo : Geometry p m d V J B) (even : J % 2 = 0)
    (A : Coeffs p n) (b : ZMod p) (t : ZMod m)
    (upper : (((pts A b V J) ×ˢ (pts A b V J)).filter (fun ab =>
        (proj V ab.1 + proj V ab.2) % (m:ℤ) = (t.val:ℤ)%m)).card ≤ 60) :
    let S := projected A b V J m
    1 ≤ ((S ×ˢ S).filter fun z => z.1 + z.2 = t).card ∧
      ((S ×ˢ S).filter fun z => z.1 + z.2 = t).card ≤ 60 := by
  let _ : NeZero m := ⟨by have h := geo.hm; omega⟩
  let L := pts A b V J
  let f (w : Pt) := (proj V w : ZMod m)
  let F (ab : Pt × Pt) := (f ab.1, f ab.2)
  let U := (L ×ˢ L).filter fun z => (proj V z.1 + proj V z.2) % (m:ℤ) = (t.val:ℤ) % m
  have sum_iff (x y : Pt) : f x + f y = t ↔
      (proj V x + proj V y) % (m:ℤ) = (t.val:ℤ) % m := by
    rw [← ZMod.intCast_eq_intCast_iff', Int.cast_add, Int.cast_natCast,
       ZMod.natCast_zmod_val]
  have eq : (((L.image f) ×ˢ (L.image f)).filter fun z => z.1 + z.2 = t) = U.image F := by
    ext z
    rcases z with ⟨x,y⟩
    constructor
    · intro hz
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha,hb'⟩,(sum_iff a b).mp hs⟩,rfl⟩
    · intro hz
      obtain ⟨⟨a,b⟩,hm,he⟩ := Finset.mem_image.mp hz
      rw [← he]
      obtain ⟨hp',hs⟩ := Finset.mem_filter.mp hm
      obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem f ha,Finset.mem_image_of_mem f hb'⟩,(sum_iff a b).mpr hs⟩
  change 1 ≤ (((L.image f) ×ˢ (L.image f)).filter fun z => z.1 + z.2 = t).card ∧
    (((L.image f) ×ˢ (L.image f)).filter fun z => z.1 + z.2 = t).card ≤ 60
  rw [eq]
  constructor
  · obtain ⟨w,hw,v,hv,hs⟩ := coverage geo even A b t.val
    exact Finset.card_pos.mpr ⟨F (w,v),Finset.mem_image_of_mem F
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw,hv⟩,hs⟩)⟩
  · exact Finset.card_image_le.trans upper

end Ruzsa
