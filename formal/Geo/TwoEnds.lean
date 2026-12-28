import Geo.Arcs

namespace Ruzsa.Geo
def stepSize (P : ℤ) (n : ℕ) := if n = 1 then P else P/2
def gap (B : Bool) (P G : ℤ) (n : ℕ) :=
  if n = 1 ∨ B then 5*P-G else G-9*P/2

def oppositeCodes (B : Bool) (n : ℕ) : List Code :=
  if n = 1 then [box 4 0,box (-16) 4]
  else if B then [box 4 0,box (-16) 4,box 2 0,box (-18) 4]
  else [box 4 0,box 22 (-4),box 2 0,box 20 (-4)]

def sameCodes (n : ℕ) : List Code :=
  if n = 1 then wings 0 else wings 0 ++ wings 1

private theorem sep_step {B x} (hx : Domain B x) (hp : x.p%8=0) (n : ℕ) :
    let q := stepSize x.p n
    let μ := gap B x.p x.g n
    x.p ≤ 2*q ∧ μ ≤ q ∧ ∀ k : ℤ, q*k ≤ x.g-2*x.p-μ ∨ x.g-2*x.p+μ ≤ q*k := by
  have hg := hx.g_bounds
  dsimp only [stepSize,gap]
  by_cases hn : n = 1
  · simp only [hn,ite_true,true_or]
    refine ⟨by omega,by omega,fun k => ?_⟩
    by_cases l : k ≤ 2
    · have := mul_le_mul_of_nonneg_left l hg.1.le
      omega
    have := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) hg.1.le
    omega
  · simp only [hn,ite_false,false_or]
    have hq : 0 ≤ x.p/2 := by omega
    refine ⟨by omega,?_,fun k => ?_⟩
    · cases B <;> simp [Domain] at hx ⊢ <;> omega
    by_cases l : k ≤ 5
    · have := mul_le_mul_of_nonneg_left l hq
      cases B <;> simp [Domain] at hx ⊢ <;> omega
    have := mul_le_mul_of_nonneg_left (show 6 ≤ k by omega) hq
    cases B <;> simp [Domain] at hx ⊢ <;> omega

private theorem opp_count {B x n D} (hx : Domain B x) (hp : x.p%8=0) (hg : x.g%8=0)
    (S : Labels) (g : Grid S (stepSize x.p n))
    (h : ∀ w ∈ S, (|D|-(x.g-x.p)/2 < w.2 ∧ w.2 < x.p-(x.g-x.p)/2) ∨
      (|D|+(x.g-x.p)/2-x.p < w.2 ∧ w.2 < (x.g-x.p)/2)) :
    S.card ≤ units x.p x.g D (oppositeCodes B n) := by
  have hb := hx.g_bounds
  obtain ⟨hq,hm,hse⟩ := sep_step hx hp n
  have he : 2*((x.g-x.p)/2)-x.p = x.g-2*x.p := by omega
  rw [← he] at hse
  obtain ⟨a,b,c,d,e,f⟩ := opposite hb.1 (abs_nonneg D) (by omega) hq hm hse g h
  by_cases hn : n=1
  · simp only [stepSize,gap,oppositeCodes,hn,ite_true,true_or] at a d ⊢
    apply two_units (a trivial)
    · intro k
      have h₁ := abs_lt.mp (c k)
      norm_num [Code.matches,box]
      omega
    · intro k
      have h₂ := abs_lt.mp (d k)
      norm_num [Code.matches,box]
      omega
  · have c' (k : 1 ≤ S.card) := abs_lt.mp (c k)
    have d' (k : 2 ≤ S.card) := abs_lt.mp (d k)
    have e' (k : 3 ≤ S.card) := abs_lt.mp (e k)
    have f' (k : 4 ≤ S.card) := abs_lt.mp (f k)
    cases B <;> simp only [stepSize,gap,oppositeCodes,hn,ite_false,false_or,
      Bool.false_eq_true,ite_true] at d' e' f' ⊢
    all_goals
      apply four_units b
      · intro k; have := c' k; norm_num [Code.matches,box]; omega
      · intro k; have := d' k; norm_num [Code.matches,box]; omega
      · intro k; have := e' k; norm_num [Code.matches,box]; omega
      · intro k; have := f' k; norm_num [Code.matches,box]; omega

private theorem wing_zero {P G D : ℤ} (h : G-3*P < |D| ∧ |D| < G-P) :
    1 ≤ units P G D (wings 0) := by
  simp only [wings,units_cons]
  rcases le_total 0 D with hD|hD
  · rw [abs_of_nonneg hD] at h
    norm_num [Code.matches]
    split_ifs <;> omega
  · rw [abs_of_nonpos hD] at h
    norm_num [Code.matches]
    split_ifs <;> omega

private theorem wing_one {P G D : ℤ} (h : 2*G-5*P < 2*|D| ∧ 2*|D| < 2*G-3*P) :
    1 ≤ units P G D (wings 1) := by
  simp only [wings,units_cons]
  rcases le_total 0 D with hD|hD
  · rw [abs_of_nonneg hD] at h
    norm_num [Code.matches]
    split_ifs <;> omega
  · rw [abs_of_nonpos hD] at h
    norm_num [Code.matches]
    split_ifs <;> omega

private theorem upper_count {B x n D} (hx : Domain B x) (hp : x.p%8=0) (hg : x.g%8=0)
    (S : Labels) (g : Grid S (stepSize x.p n))
    (h : ∀ w ∈ S, ((x.g-x.p)/2-x.p < w.2 ∧ w.2 < (x.g-x.p)/2) ∧
      ((x.g-x.p)/2-x.p < |D|-w.2 ∧ |D|-w.2 < (x.g-x.p)/2)) :
    S.card ≤ units x.p x.g D (sameCodes n) := by
  have hb := hx.g_bounds
  have hq := (sep_step hx hp n).1
  obtain ⟨a,b,c,d⟩ := same_end hb.1 hq g h
  by_cases h0 : S.card = 0
  · omega
  have h₀ := c (by omega)
  have w₀ : 1 ≤ units x.p x.g D (wings 0) := wing_zero (by omega)
  by_cases hn : n=1
  · have h₁ := a (by simp [stepSize,hn])
    simpa only [sameCodes,hn,ite_true] using h₁.trans w₀
  · simp only [sameCodes,hn,ite_false,units_append]
    by_cases h1 : S.card = 1
    · omega
    have h₂ := d (by omega)
    have w₁ : 1 ≤ units x.p x.g D (wings 1) := wing_one (by omega)
    omega

/-- The two-end estimate, including repeated phases when G=5P. -/
theorem two_ends {B x i j D n} (hx : Domain B x) (hp : x.p%8=0) (hg : x.g%8=0)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hn : n = 1 ∨ n = 2) (S : Labels)
    (g : Grid S (stepSize x.p n))
    (h : ∀ w ∈ S, win x.p x.g i w.2 ∧ win x.p x.g j (D-w.2)) :
    S.card ≤ vertical B x.p x.g i j n D := by
  have hb := hx.g_bounds
  obtain ⟨W,hw,gw,hw'⟩ := reflect_wins g h
  let A := W.filter fun w => w.2 < 0 ∨ |D|-w.2 < 0
  let C := W.filter fun w => ¬ (w.2 < 0 ∨ |D|-w.2 < 0)
  have hadd : A.card + C.card = W.card :=
    Finset.card_filter_add_card_filter_not (fun w : ℤ × ℤ => w.2 < 0 ∨ |D|-w.2 < 0)
  have hpos := abs_nonneg D
  have hA : A.card ≤ units x.p x.g D (oppositeCodes B n) := by
    apply opp_count hx hp hg A (gw.sub (Finset.filter_subset _ _))
    intro w hw
    obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hw
    have hz₁ := winEnd hi (hw' w hw).1
    have hz₂ := winEnd hj (hw' w hw).2
    omega
  have hC : C.card ≤ units x.p x.g D (sameCodes n) := by
    apply upper_count hx hp hg C (gw.sub (Finset.filter_subset _ _))
    intro w hw
    obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hw
    have hz₁ := winEnd hi (hw' w hw).1
    have hz₂ := winEnd hj (hw' w hw).2
    omega
  have he : specs B i j n = oppositeCodes B n ++ sameCodes n := by
    rcases hn with rfl|rfl <;> simp [specs,oppositeCodes,sameCodes,
      show ¬ i < 2 by omega,show ¬ j < 2 by omega,List.append_assoc]
  change S.card ≤ units x.p x.g D (specs B i j n)
  rw [he,units_append,← hw,← hadd]
  exact Nat.add_le_add hA hC

end Ruzsa.Geo

