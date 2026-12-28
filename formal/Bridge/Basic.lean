import Std

/-!
Ordered representations in a cyclic group, including equal summands.
The computational interface uses lists, with no multiplicity assumptions
on the integer witness before reduction modulo m.
-/
namespace Ruzsa

def Good (m : Nat) : Prop :=
  ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x < m) ∧
    ∀ t : Nat, t < m →
      1 ≤ ((A.flatMap fun x => A.map fun y => (x+y)%m).count t) ∧
      ((A.flatMap fun x => A.map fun y => (x+y)%m).count t) ≤ 60

namespace Bridge

def sums (C : List Nat) : List Nat :=
  C.flatMap fun x => C.map fun y => x + y

def folded (m : Nat) (C : List Nat) : List Nat :=
  C.flatMap fun x => C.map fun y => (x+y)%m

theorem folded_eq_map (m : Nat) (C : List Nat) :
    folded m C = (sums C).map (· % m) := by
  simp only [folded, sums, List.map_flatMap, List.map_map, Function.comp_def]

theorem folded_residue (m : Nat) (C : List Nat) :
    folded m (C.map (· % m)) = folded m C := by
  simp only [folded, List.flatMap_map, List.map_map, Function.comp_def]
  congr 1
  funext x
  congr 1
  funext y
  exact (Nat.add_mod x y m).symm

private theorem choose_unique (C : List Nat) :
    ∃ A : List Nat, A.Nodup ∧ A.Sublist C ∧ ∀ x ∈ C, x ∈ A := by
  induction C with
  | nil => exact ⟨[], by simp⟩
  | cons c C ih =>
    obtain ⟨A, hn, hs, ha⟩ := ih
    by_cases h : c ∈ A
    · refine ⟨A, hn, hs.cons c, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h
      · exact ha x hx
    · refine ⟨c::A, List.nodup_cons.mpr ⟨h,hn⟩, hs.cons_cons c, ?_⟩
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (ha x))

private theorem pair_sublist {A B : List Nat} (m : Nat) (h : A.Sublist B) :
    (folded m A).Sublist (folded m B) := by
  have aux {X Y : List Nat} (s : X.Sublist Y) :
      (X.flatMap fun x => A.map fun y => (x+y)%m).Sublist
        (Y.flatMap fun x => B.map fun y => (x+y)%m) := by
    induction s with
    | slnil => exact .slnil
    | cons x _ ih =>
      rw [List.flatMap_cons]
      exact List.sublist_append_of_sublist_right ih
    | cons_cons x _ ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h.map (fun y => (x+y)%m)).append ih
  exact aux h

/-- Only a multiset of labels is needed. Reduction and deletion of duplicates
preserve positivity and cannot increase any representation count. -/
theorem good_of_folded {m : Nat} (hm : 0 < m) (C : List Nat)
    (h : ∀ t < m, 1 ≤ (folded m C).count t ∧ (folded m C).count t ≤ 60) :
    Good m := by
  let B := C.map (· % m)
  have hb : ∀ t < m, 1 ≤ (folded m B).count t ∧ (folded m B).count t ≤ 60 := by
    simpa only [B, folded_residue] using h
  obtain ⟨A, hn, hs, ha⟩ := choose_unique B
  refine ⟨A, hn, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs.subset hx)
    exact Nat.mod_lt _ hm
  · intro t ht
    change 1 ≤ (folded m A).count t ∧ (folded m A).count t ≤ 60
    refine ⟨?_, Nat.le_trans ((pair_sublist m hs).count_le t) (hb t ht).2⟩
    have hv : t ∈ folded m B := List.count_pos_iff.mp (hb t ht).1
    obtain ⟨x,hx,hrow⟩ := List.mem_flatMap.mp hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hrow
    exact List.count_pos_iff.mpr
      (List.mem_flatMap.mpr ⟨x,ha x hx,List.mem_map.mpr ⟨y,ha y hy,rfl⟩⟩)

private theorem mod_two_iff {x t m : Nat} (ht : t < m) (hx : x < 2*m) :
    x % m = t ↔ x = t ∨ x = t+m := by
  by_cases h : x < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (show m ≤ x by omega), Nat.mod_eq_of_lt (show x-m < m by omega)]
    omega

/-- Ordinary sums in [0,2m) contribute exactly at the two indicated lifts. -/
theorem count_mod_two (xs : List Nat) {m t : Nat} (ht : t < m)
    (hs : ∀ x ∈ xs, x < 2*m) :
    (xs.map (· % m)).count t = xs.count t + xs.count (t+m) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := mod_two_iff ht (hs x (by simp))
    have ih' := ih (fun y hy => hs y (by simp [hy]))
    simp only [List.map_cons, List.count_cons, ih', beq_iff_eq, hx]
    split <;> split <;> split <;> omega

/-- H consecutive positive sums suffice for every modulus up to H. -/
theorem covered_by_run (xs : List Nat) {m H start t : Nat} (ht : t < m) (hm : m ≤ H)
    (run : ∀ z, start ≤ z → z < start+H → 0 < xs.count z) :
    0 < (xs.map (· % m)).count t := by
  have h : start % m < m := Nat.mod_lt _ (by omega)
  apply List.count_pos_iff.mpr
  apply List.mem_map.mpr
  by_cases hst : start % m ≤ t
  · let d := t - start % m
    refine ⟨start + d, List.count_pos_iff.mp (run _ (by omega) (by unfold d; omega)), ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < m by unfold d; omega)]
    rw [show start % m + d = t by unfold d; omega, Nat.mod_eq_of_lt ht]
  · let d := m + t - start % m
    refine ⟨start + d, List.count_pos_iff.mp (run _ (by omega) (by unfold d; omega)), ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < m by unfold d; omega)]
    rw [show start % m + d = m+t by unfold d; omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- All logical conditions for one interval row. The separation field
is required only for actually populated frequencies. -/
structure Window (C : List Nat) (L H : Nat) : Prop where
  short : ∀ z ∈ sums C, z < 2*L
  run : ∃ start, ∀ z, start ≤ z → z < start+H → 0 < (sums C).count z
  peak : ∀ z, (sums C).count z ≤ 60
  separation : ∀ x y, 60 < (sums C).count x + (sums C).count y → y < x+L

theorem Window.good {C : List Nat} {L H : Nat} (w : Window C L H)
    {m : Nat} (hm : 0 < m) (hl : L ≤ m) (hu : m ≤ H) : Good m := by
  apply good_of_folded hm C
  intro t ht
  rw [folded_eq_map]
  obtain ⟨start, run⟩ := w.run
  refine ⟨covered_by_run _ ht hu run, ?_⟩
  rw [count_mod_two _ ht (fun x hx => Nat.lt_of_lt_of_le (w.short x hx) (by omega))]
  apply Nat.le_of_not_gt
  intro bad
  have := w.separation t (t+m) bad
  omega

end Bridge
end Ruzsa
