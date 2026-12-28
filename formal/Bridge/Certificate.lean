import Bridge.Triangle

namespace Ruzsa.Bridge

private theorem mod_three_iff {x t m : Nat} (ht : t < m) (hx : x < 3*m) :
    x%m=t ↔ x=t ∨ x=t+m ∨ x=t+2*m := by
  by_cases h : x < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (show m ≤ x by omega)]
  by_cases h' : x-m < m
  · rw [Nat.mod_eq_of_lt h']
    omega
  rw [Nat.mod_eq_sub_mod (show m ≤ x-m by omega),
      Nat.mod_eq_of_lt (show x-m-m < m by omega)]
  omega

theorem count_mod_three (xs : List Nat) {m t : Nat} (ht : t < m)
    (hs : ∀ x ∈ xs, x < 3*m) :
    (xs.map (· % m)).count t = xs.count t + xs.count (t+m) + xs.count (t+2*m) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := mod_three_iff ht (hs x (by simp))
    have ih' := ih (fun y hy => hs y (by simp [hy]))
    simp only [List.map_cons, List.count_cons, ih', beq_iff_eq, hx]
    split <;> split <;> split <;> split <;> omega

def short (n : Nat) (C : List Nat) : Bool := C.all (fun x => decide (2*x < n))

theorem short_sound {C : List Nat} {n : Nat} (h : short n C = true) :
    ∀ z ∈ sums C, z < n := by
  have hc : ∀ x ∈ C, 2*x < n := by simpa [short] using h
  intro z hz
  obtain ⟨x,hx,hrow⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hrow
  have := hc x hx
  have := hc y hy
  omega

theorem read_all {C : List Nat} {n : Nat} (h : short n C = true) (t : Nat) :
    read (ordinary n C) t = (sums C).count t := by
  by_cases ht : t < n
  · exact read_ordinary C ht
  · have hs : t ∉ sums C := fun hv => ht (short_sound h t hv)
    have ha : (ordinary n C).size = n := by
      simp [ordinary]
    simp [read, ha, ht, List.count_eq_zero_of_not_mem hs]

/-- Histogram computed once per row. There are at most three lifts. -/
def folds (n L U : Nat) (C : List Nat) : Bool :=
  let a := ordinary n C
  decide (0 < L ∧ n ≤ 3*L) && short n C &&
    below (fun j =>
      let m := L+j
      below (fun t =>
        let v := read a t + read a (t+m) + read a (t+2*m)
        decide (1 ≤ v ∧ v ≤ 60)) m) (U+1-L)

theorem folds_sound {n L U : Nat} {C : List Nat} (checked : folds n L U C = true)
    (m : Nat) (hl : L ≤ m) (hu : m ≤ U) : Ruzsa.Good m := by
  simp only [folds, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hL,hn⟩,hs⟩,hall⟩ := checked
  have test := (below_spec _ _).mp hall (m-L) (by omega)
  simp only [Nat.add_sub_of_le hl] at test
  apply good_of_folded (by omega) C
  intro t ht
  rw [folded_eq_map, count_mod_three _ ht (fun x hx => Nat.lt_of_lt_of_le
    (short_sound hs x hx) (by omega))]
  have h := (below_spec _ _).mp test t ht
  simpa only [read_all hs, decide_eq_true_eq] using h

/-- External numbers in caps are untrusted. They are checked at every
occupied sum, and pairs of frequencies are bounded by antitonicity. -/
def windowCheck (n L U start : Nat) (C : List Nat) (caps : Array Nat) : Bool :=
  let r := ordinary n C
  decide (n ≤ 2*L ∧ start+U ≤ n) && short n C &&
    below (fun i => below (fun j => decide (i ≤ j → read caps j ≤ read caps i)) 61) 61 &&
    below (fun z =>
      let c := read r z
      decide (c ≤ 60 ∧ (start ≤ z → z < start+U → 0 < c) ∧
        (0 < c → z ≤ read caps c ∧ read caps (61-c) < z+L))) n

theorem windowCheck_sound {n L U start : Nat} {C : List Nat} {caps : Array Nat}
    (checked : windowCheck n L U start C caps = true) : Window C L U := by
  simp only [windowCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨hn,hs⟩,hc⟩,hanti⟩,hall⟩ := checked
  have antitone : ∀ i j : Nat, i ≤ j → j ≤ 60 → read caps j ≤ read caps i := by
    intro i j hij hj
    have h := (below_spec _ _).mp ((below_spec _ _).mp hanti i (by omega)) j (by omega)
    exact of_decide_eq_true h hij
  have inspect : ∀ z, (sums C).count z ≤ 60 ∧
      (start ≤ z → z < start+U → 0 < (sums C).count z) ∧
      (0 < (sums C).count z → z ≤ read caps ((sums C).count z) ∧
        read caps (61-(sums C).count z) < z+L) := by
    intro z
    by_cases hz : z < n
    · have h := (below_spec _ _).mp hall z hz
      simpa only [read_all hc, decide_eq_true_eq] using h
    · have hz' : z ∉ sums C := fun h => hz (short_sound hc z h)
      rw [List.count_eq_zero_of_not_mem hz']
      omega
  refine ⟨fun z h => Nat.lt_of_lt_of_le (short_sound hc z h) hn,
          ⟨start,fun z => (inspect z).2.1⟩,fun z => (inspect z).1,?_⟩
  intro x y bad
  have hx := (inspect x).1
  have hy := (inspect y).1
  have left := ((inspect x).2.2 (by omega)).2
  have right := ((inspect y).2.2 (by omega)).1
  exact Nat.lt_of_le_of_lt (Nat.le_trans right (antitone _ _ (by omega) hy)) left

end Ruzsa.Bridge

