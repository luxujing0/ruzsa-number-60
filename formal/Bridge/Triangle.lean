import Bridge.Histogram

/-!
An unordered-pair implementation of the ordinary histogram. The diagonal
has weight one, and an off-diagonal entry at a later list position has
weight two. Distinctness of list entries is not needed.
-/
namespace Ruzsa.Bridge

private theorem splitColumn (xs ys : List Nat) (x t : Nat) :
    (ys.flatMap fun y => (x::xs).map (fun z => y+z)).count t =
    (ys.flatMap fun y => xs.map (fun z => y+z)).count t +
    (ys.map (fun y => x+y)).count t := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, ih]
    simp only [List.map_cons, List.count_append, List.count_cons]
    rw [Nat.add_comm y x]
    omega

private theorem splitDiagonal (xs : List Nat) (x t : Nat) :
    (sums (x::xs)).count t =
    (sums xs).count t + 2*(xs.map (fun y => x+y)).count t + if x+x == t then 1 else 0 := by
  unfold sums
  rw [List.flatMap_cons, List.count_append, splitColumn, List.map_cons, List.count_cons]
  omega

@[inline] def bump2 (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i < a.size then a.set i (a[i]+2) else a

@[simp] theorem size_bump2 (a : Array Nat) (i : Nat) : (bump2 a i).size = a.size := by
  unfold bump2
  split <;> simp

private theorem read_bump2 (a : Array Nat) {t : Nat} (ht : t < a.size) (i : Nat) :
    read (bump2 a i) t = read a t + 2*(if i == t then 1 else 0) := by
  by_cases hi : i < a.size
  · by_cases h : i=t
    · subst i
      simp [read,bump2,ht]
    · simp [read,bump2,hi,ht,h]
  · have h : i ≠ t := by omega
    simp [bump2,hi,h]

@[inline] def addRow (x : Nat) (xs : List Nat) (a : Array Nat) : Array Nat :=
  xs.foldl (fun b y => bump2 b (x+y)) a

@[simp] theorem size_addRow (x : Nat) (xs : List Nat) (a : Array Nat) :
    (addRow x xs a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    change (addRow x ys (bump2 a (x+y))).size = _
    rw [ih, size_bump2]

private theorem read_addRow (x : Nat) (xs : List Nat) (a : Array Nat)
    {t : Nat} (ht : t < a.size) :
    read (addRow x xs a) t = read a t + 2*(xs.map (fun y => x+y)).count t := by
  induction xs generalizing a with
  | nil => simp [addRow]
  | cons y ys ih =>
    change read (addRow x ys (bump2 a (x+y))) t = _
    rw [ih _ (by simpa), read_bump2 a ht, List.map_cons, List.count_cons]
    omega

def triangle : List Nat → Array Nat → Array Nat
  | [],a => a
  | x::xs,a => triangle xs (addRow x xs (bump a (x+x)))

@[simp] theorem size_triangle (xs : List Nat) (a : Array Nat) :
    (triangle xs a).size = a.size := by
  induction xs generalizing a <;> simp [triangle, *]

private theorem read_triangle (xs : List Nat) (a : Array Nat) {t : Nat}
    (ht : t < a.size) :
    read (triangle xs a) t = read a t + (sums xs).count t := by
  induction xs generalizing a with
  | nil => simp [triangle,sums]
  | cons x xs ih =>
    rw [triangle, ih _ (by simpa), read_addRow _ _ _ (by simpa),
        read_bump a ht, splitDiagonal]
    omega

def ordinary (n : Nat) (xs : List Nat) := triangle xs (Array.replicate n 0)

theorem read_ordinary (C : List Nat) {n t : Nat} (ht : t < n) :
    read (ordinary n C) t = (sums C).count t := by
  unfold ordinary
  rw [read_triangle _ _ (by simpa)]
  simp [read,ht]

end Ruzsa.Bridge

