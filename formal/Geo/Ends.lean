import Geo.Spacing
namespace Ruzsa.Geo

/-- A compact way to sum a small list of nested threshold tests. -/
def units (P G D : ℤ) (l : List Code) := (l.filter (Code.matches P G D)).length

theorem units_append (P G D : ℤ) (l k : List Code) :
    units P G D (l ++ k) = units P G D l + units P G D k := by
  simp [units]

theorem units_cons (P G D : ℤ) (w : Code) (l : List Code) :
    units P G D (w::l) = (if w.matches P G D = true then 1 else 0) + units P G D l := by
  simp only [units,List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem two_units {P G D : ℤ} {N : ℕ} {a b : Code} (h : N ≤ 2)
    (h₁ : 1 ≤ N → a.matches P G D = true) (h₂ : 2 ≤ N → b.matches P G D = true) :
    N ≤ units P G D [a,b] := by
  rw [units_cons,units_cons]
  by_cases e : N < 1
  · omega
  rw [ite_eq_left (h₁ (by omega))]
  by_cases e : N < 2
  · omega
  rw [ite_eq_left (h₂ (by omega))]
  omega

theorem four_units {P G D : ℤ} {N : ℕ} {a b c d : Code} (h : N ≤ 4)
    (h₁ : 1 ≤ N → a.matches P G D = true) (h₂ : 2 ≤ N → b.matches P G D = true)
    (h₃ : 3 ≤ N → c.matches P G D = true) (h₄ : 4 ≤ N → d.matches P G D = true) :
    N ≤ units P G D [a,b,c,d] := by
  rw [units_cons,units_cons,units_cons,units_cons]
  by_cases e : N < 1
  · omega
  rw [ite_eq_left (h₁ (by omega))]
  by_cases e : N < 2
  · omega
  rw [ite_eq_left (h₂ (by omega))]
  by_cases e : N < 3
  · omega
  rw [ite_eq_left (h₃ (by omega))]
  by_cases e : N < 4
  · omega
  rw [ite_eq_left (h₄ (by omega))]
  omega

theorem winEnd {P G i z} (hi : 2 ≤ i) (h : win P G i z) :
    (-((G-P)/2) < z ∧ z < P-(G-P)/2) ∨ ((G-P)/2-P < z ∧ z < (G-P)/2) := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp only [win,rad,ite_eq_right h0,ite_eq_right h1,abs_lt,lt_abs] at h
  omega

/-- A full window and a window retaining just its two ends. -/
theorem mixed {B x i j D} (hx : Domain B x) (hp : x.p % 8 = 0) (hg : x.g % 8 = 0)
    (hi : i < 2) (hj : 2 ≤ j) (S : Labels) (g : Grid S x.p)
    (h : ∀ u ∈ S, win x.p x.g i u.2 ∧ win x.p x.g j (D-u.2)) :
    S.card ≤ vertical B x.p x.g i j 1 D := by
  have hh := hx.g_bounds
  let A := S.filter fun w => D-w.2 < 0
  let C := S.filter fun w => ¬ D-w.2 < 0
  have hadd : A.card + C.card = S.card :=
    S.card_filter_add_card_filter_not (fun w => D-w.2 < 0)
  have hA : ∀ w ∈ A, -((x.g-x.p)/2) < D-w.2 ∧ D-w.2 < x.p-(x.g-x.p)/2 := by
    intro w hw
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hw
    have := winEnd hj (h w hm).2
    omega
  have hC : ∀ w ∈ C, (x.g-x.p)/2-x.p < D-w.2 ∧ D-w.2 < (x.g-x.p)/2 := by
    intro w hw
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hw
    have := winEnd hj (h w hm).2
    omega
  have ha : A.card ≤ 1 := by
    by_contra hn
    obtain ⟨a,ha,b,hb,hc⟩ := (g.sub (show A ⊆ S from Finset.filter_subset _ _)).span_of_lt
      hh.1 (show 1 < A.card by omega)
    have := hA a ha
    have := hA b hb
    norm_num at hc
    omega
  have hc : C.card ≤ 1 := by
    by_contra hn
    obtain ⟨a,ha,b,hb,hc⟩ := (g.sub (show C ⊆ S from Finset.filter_subset _ _)).span_of_lt
      hh.1 (show 1 < C.card by omega)
    have := hC a ha
    have := hC b hb
    norm_num at hc
    omega
  have he : ∀ w ∈ S, -rad x.p x.g i < w.2 ∧ w.2 < rad x.p x.g i :=
    fun w hw => abs_lt.mp (h w hw).1.1
  unfold vertical specs
  rw [ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_right (by omega : ¬ j < 2),ite_eq_left hi]
  apply two_units (by omega)
  · intro hpos
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
    have hw₁ := he w hw
    have hw₂ := winEnd hj (h w hw).2
    interval_cases i <;> norm_num [rad,Code.matches,box] at hw₁ ⊢ <;> omega
  · intro hpos
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    have h₁ := he a (Finset.mem_filter.mp ha).1
    have h₂ := he c (Finset.mem_filter.mp hc).1
    have := hA a ha
    have := hC c hc
    interval_cases i <;> norm_num [rad,Code.matches,box] at h₁ h₂ ⊢ <;> omega

end Ruzsa.Geo

