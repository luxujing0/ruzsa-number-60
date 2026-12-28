import ProjectedSet

/-!
The 30 unordered pairs of Section 9.1 are supplied as pairs of labels.
The checker verifies the arithmetic and windows for each label, then
counts distinct ordered pairs after projection. It does not enumerate
the ambient group or inspect the output of the example programs.
-/
namespace Ruzsa.Example
open Params

local instance : Fact (Nat.Prime 1637) := ⟨by decide +kernel⟩

private theorem sign8 : legendreSym 1637 8 = -1 := by
  apply (legendreSym.eq_one_or_neg_one 1637 (a := 8) (by decide +kernel)).resolve_left
  intro h
  have hx := legendreSym.eq_pow 1637 8
  rw [h] at hx
  exact (by decide +kernel :
    ¬ ((1:ℤ) : ZMod 1637) = ((8:ℤ) : ZMod 1637) ^ (1637/2 : ℕ)) hx

private theorem sign15 : legendreSym 1637 15 = 1 := by
  apply (legendreSym.eq_one_or_neg_one 1637 (a := 15) (by decide +kernel)).resolve_right
  intro h
  have hx := legendreSym.eq_pow 1637 15
  rw [h] at hx
  exact (by decide +kernel :
    ¬ ((-1:ℤ) : ZMod 1637) = ((15:ℤ) : ZMod 1637) ^ (1637/2 : ℕ)) hx

def coeff : Coeffs 1637 2 where
  a i := 2 + i.val
  step := 1
  ap := by intro i; simp
  bound := by decide +kernel
  nz := by decide +kernel
  sum_ne := by decide +kernel
  sign02 := by
    convert sign8 using 1
    exact congrArg (quadraticChar (ZMod 1637)) (by decide +kernel)
  sign13 := by
    convert sign15 using 1
    exact congrArg (quadraticChar (ZMod 1637)) (by decide +kernel)

theorem geometry : Geometry 1637 119746461 4 8130 111700 true := by
  constructor <;> norm_num [Geo.Domain]

noncomputable def basis : Finset (ZMod 119746461) :=
  projected coeff 1330 8130 111700 119746461

theorem counts_of_domains (checked : ∀ B, Geo.verifyTen B = true) (t : ZMod 119746461) :
    1 ≤ ((basis ×ˢ basis).filter fun z => z.1 + z.2 = t).card ∧
    ((basis ×ˢ basis).filter fun z => z.1 + z.2 = t).card ≤ 60 :=
  projected_counts_at (p := 1637) (m := 119746461) geometry (by decide)
    coeff 1330 t (projection_upper checked geometry coeff 1330 (by decide) (by decide +kernel) t.val)

private def rows : List (Pt × Pt) := [
  ((2, 13917, -4532), (2, 13194, 687)),
  ((2, 13917, 379), (2, 13194, -4224)),
  ((1, 11177, -5794), (0, 1205, 1640)),
  ((1, 11177, -4157), (0, 1205, 3)),
  ((1, 11177, -2520), (0, 1205, -1634)),
  ((1, 10966, -4838), (0, 1416, 684)),
  ((1, 10966, -3201), (0, 1416, -953)),
  ((1, 10966, -1564), (0, 1416, -2590)),
  ((1, 9540, -4157), (0, 2842, 3)),
  ((1, 9540, -2520), (0, 2842, -1634)),
  ((1, 9540, -883), (0, 2842, -3271)),
  ((1, 9329, -4838), (0, 3053, 684)),
  ((1, 9329, -3201), (0, 3053, -953)),
  ((1, 9329, -1564), (0, 3053, -2590)),
  ((1, 8968, -4486), (2, 18142, -7489)),
  ((1, 8832, -4384), (2, 18278, -7591)),
  ((1, 8392, -1424), (2, 18719, -2421)),
  ((1, 7903, -4157), (0, 4479, 3)),
  ((1, 7903, -2520), (0, 4479, -1634)),
  ((1, 7903, -883), (0, 4479, -3271)),
  ((1, 7692, -3201), (0, 4690, -953)),
  ((1, 7692, -1564), (0, 4690, -2590)),
  ((1, 7692, 73), (0, 4690, -4227)),
  ((1, 7538, -1846), (2, 19573, -1999)),
  ((1, 6919, -3924), (3, 20192, 79)),
  ((1, 6919, 987), (3, 20192, -4832)),
  ((1, 6764, -3224), (3, 20347, -621)),
  ((1, 6764, 1687), (3, 20347, -5532)),
  ((3, 21150, -6140), (3, 20689, -5526)),
  ((3, 20927, -1837), (3, 20913, -1699))
]

private def pairs := rows ++ rows.map Prod.swap
private def residue (w : Pt) : ZMod 119746461 := (proj 8130 w : ZMod 119746461)
private def pair (z : Pt × Pt) := (residue z.1, residue z.2)
private def test (w : Pt) : Bool :=
  (Geo.digits w.1.val).any fun e => decide (
    w.2.1 = (((w.2.1 : ZMod 1637).val : ℤ)) + 1637*e ∧
    (w.2.2 : ZMod 1637) * (coeff.a w.1 : ZMod 1637) =
      ((w.2.1 : ZMod 1637) - 1330*w.1.val)^2 ∧
    Geo.win (48*1637) (24*(2*8130+1)) w.1.val
      (48*w.2.2+24*w.2.1-1-(w.1.val:ℤ)*111700))

private theorem valid_of_test (w : Pt) (h : test w = true) : valid coeff 1330 8130 111700 w := by
  unfold test at h
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp h
  obtain ⟨hx,hy,hw⟩ := of_decide_eq_true ht
  exact ⟨e,he,hx,(eq_div_iff (coeff.nz w.1)).mpr hy,hw⟩

private def good (z : Pt × Pt) : Bool :=
  test z.1 && test z.2 && decide ((pair z).1 + (pair z).2 = 19076647)

set_option maxHeartbeats 5000000 in
private theorem checks : pairs.all good = true := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem unique : (pairs.map pair).Nodup := by decide +kernel

private theorem lower_aux {α β : Type} [DecidableEq β] (W : List α) (f : α → β)
    (S : Finset β) (hu : (W.map f).Nodup) (hall : ∀ u ∈ W, f u ∈ S) :
    W.length ≤ S.card := by
  have h : (W.map f).toFinset ⊆ S := by
    intro z hz
    obtain ⟨u,hmem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact hall u hmem
  have bound := Finset.card_le_card h
  rw [List.toFinset_card_of_nodup hu,List.length_map] at bound
  exact bound

private theorem projected_lower {p n m : ℕ} [Fact p.Prime] {d V J : ℤ} {B : Bool}
    {A : Coeffs p n} {b : ZMod p} (geo : Geometry p m d V J B)
    (W : List (Pt × Pt)) (t : ZMod m)
    (hu : (W.map fun z => ((proj V z.1 : ZMod m), (proj V z.2 : ZMod m))).Nodup)
    (hw : ∀ z ∈ W, valid A b V J z.1 ∧ valid A b V J z.2 ∧
      (proj V z.1 : ZMod m) + (proj V z.2 : ZMod m) = t) :
    let S := projected A b V J m
    W.length ≤ ((S ×ˢ S).filter fun z => z.1 + z.2 = t).card := by
  refine lower_aux W _ _ hu ?_
  intro u h
  obtain ⟨h₁,h₂,hs⟩ := hw u h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨valid_mem_projected geo h₁,valid_mem_projected geo h₂⟩,hs⟩

theorem lower :
    60 ≤ ((basis ×ˢ basis).filter fun z => z.1 + z.2 = 19076647).card :=
  projected_lower (A := coeff) (b := 1330) (m := 119746461)
    geometry pairs 19076647 unique (by
      intro u hu
      have hs := List.all_eq_true.mp checks u hu
      simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hs
      exact ⟨valid_of_test u.1 hs.1.1,valid_of_test u.2 hs.1.2,hs.2⟩)

set_option maxHeartbeats 8000000 in
/-- Rows correspond to h from -1 to 3. Columns correspond to z from -5 to 3.
The five positive entries in the paper sum to 60. -/
theorem score_vector :
    (Geo.keys.map (Geo.liftBound true 8 ⟨78576,390264,111700⟩
      97774 368328 4 (-714))) =
    [0,0,0,0,0, 0,0,0,0,
     0,0,0,0,0,36,0,0,0,
     0,0,0,0,4,16,0,0,0,
     0,0,0,0,2, 2,0,0,0,
     0,0,0,0,0, 0,0,0,0] := by decide +kernel

/-- Direct upper bound at this target. Evaluate only one list of 45 scores,
so both sides of the equality are independent of the native decisions. -/
theorem upper :
    ((basis ×ˢ basis).filter fun z => z.1 + z.2 = 19076647).card ≤ 60 := by
  let t : ZMod 119746461 := 19076647
  apply (projected_counts_at (p := 1637) (m := 119746461)
    geometry (by decide) coeff 1330 t ?_).2
  apply projection_upper_at geometry coeff 1330 (by decide) (by decide +kernel)
    t.val 12382 (-4154) 8 (by decide +kernel)
  · exact geometry.liftKeys (t := t.val) (X := 12382) (Y := -4154)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · change (Geo.keys.map (Geo.liftBound true 8 ⟨78576,390264,111700⟩
      97774 368328 4 (-714))).sum ≤ 60
    rw [score_vector]
    decide +kernel

theorem attained :
    ((basis ×ˢ basis).filter fun z => z.1 + z.2 = 19076647).card = 60 :=
  Nat.le_antisymm upper lower

end Ruzsa.Example

#print axioms Ruzsa.Example.lower
#print axioms Ruzsa.Example.upper
#print axioms Ruzsa.Example.attained
