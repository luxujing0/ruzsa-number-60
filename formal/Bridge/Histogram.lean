import Bridge.Basic

/-!
A refinement proof from a streaming, array-based histogram to mathematical
list multiplicity. No proof in this module depends on native evaluation.
-/
namespace Ruzsa.Bridge

@[inline] def read (a : Array Nat) (i : Nat) : Nat :=
  if h : i < a.size then a[i] else 0

@[inline] def bump (a : Array Nat) (i : Nat) : Array Nat :=
  if h : i < a.size then a.set i (a[i]+1) else a

@[simp] theorem size_bump (a : Array Nat) (i : Nat) : (bump a i).size = a.size := by
  unfold bump
  split <;> simp

theorem read_bump (a : Array Nat) {t : Nat} (ht : t < a.size) (i : Nat) :
    read (bump a i) t = read a t + if i == t then 1 else 0 := by
  by_cases hi : i < a.size
  · by_cases h : i=t
    · subst i
      simp [read,bump,ht]
    · simp [read,bump,hi,ht,h]
  · have h : i ≠ t := by omega
    simp [bump,hi,h]

private theorem read_foldl (xs : List Nat) (a : Array Nat) {t : Nat} (ht : t < a.size) :
    read (xs.foldl bump a) t = read a t + xs.count t := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih _ (by simpa), read_bump a ht, List.count_cons]
    omega

/-- Stream the Cartesian product directly, with no list of ordered pairs. -/
@[inline] def hist (n : Nat) (f : Nat → Nat → Nat) (C : List Nat) : Array Nat :=
  C.foldl (fun a x => C.foldl (fun b y => bump b (f x y)) a) (Array.replicate n 0)

private theorem nested_eq (X Y : List Nat) (f : Nat → Nat → Nat) (a : Array Nat) :
    X.foldl (fun b x => Y.foldl (fun c y => bump c (f x y)) b) a =
    (X.flatMap fun x => Y.map (f x)).foldl bump a := by
  induction X generalizing a with
  | nil => rfl
  | cons x X ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map, ih]

theorem read_hist (C : List Nat) (f : Nat → Nat → Nat) {n t : Nat} (ht : t < n) :
    read (hist n f C) t = (C.flatMap fun x => C.map (f x)).count t := by
  unfold hist
  rw [nested_eq, read_foldl _ _ (by simpa)]
  simp [read, ht]

/-- A tail-recursive test of every integer in [0,n). -/
def below (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && below test n

theorem below_spec (test : Nat → Bool) (n : Nat) :
    below test n = true ↔ ∀ i < n, test i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,hs⟩ i hi
      by_cases h : i=n
      · exact h ▸ hn
      · exact hs i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

def direct (m : Nat) (C : List Nat) : Bool :=
  let a := hist m (fun x y => (x+y)%m) C
  below (fun t => let v := read a t; decide (1 ≤ v ∧ v ≤ 60)) m

theorem direct_sound (m : Nat) (hm : 0 < m) (C : List Nat)
    (checked : direct m C = true) : Ruzsa.Good m := by
  apply good_of_folded hm C
  intro t ht
  have h := (below_spec _ _).mp checked t ht
  simp only [decide_eq_true_eq, read_hist C _ ht] at h
  exact h

def initial (m : Nat) : List Nat :=
  List.range (min m 36) ++
    (((List.range 160).map fun k => 36*(k+1) - (k+1)*(k+1)/80).takeWhile (· < m))

def initialCheck (n : Nat) : Bool :=
  below (fun k => direct (k+1) (initial (k+1))) n

theorem initial_sound (n : Nat) (checked : initialCheck n = true)
    (m : Nat) (hm : 0 < m) (hu : m ≤ n) : Ruzsa.Good m := by
  have h := (below_spec _ _).mp checked (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at h
  exact direct_sound m hm _ h

end Ruzsa.Bridge

