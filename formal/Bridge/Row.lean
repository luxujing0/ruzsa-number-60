import Bridge.Certificate

namespace Ruzsa.Bridge

/-- Nothing about the provenance of a row or the primality of p is trusted.
The verifier below uses these fields only to produce concrete witnesses. -/
structure Row where
  p : Nat
  lo : Nat
  hi : Nat
  b : Nat
  shift : Nat
  inverse : Array Nat
  caps : Array Nat
  deriving Inhabited

def Row.P (a : Row) := 9*a.p*a.p

private def retain (a : Row) (i z : Nat) : Bool :=
  let P := a.P
  let left := 8*z
  let right := 8*(3*P/2)+1
  let d := left - right + (right - left)
  let w := if i==0 then 4*(a.hi-P) else if i==1 then 4*P+2*a.hi else 12*P
  decide (d < w ∧ (i < 2 ∨ 4*P < d))

private def raw (a : Row) : List Nat :=
  let p := a.p
  let P := a.P
  let u := (9*p-1)/2
  (List.range 4).flatMap fun i =>
    (List.range (if i < 2 then 3 else 2)).flatMap fun j =>
      let d := 4*i + if i < 2 then j else 3*j
      (List.range p).flatMap fun t =>
        let f := t*t*read a.inverse i % p
        let x := (t+a.b*i)%p
        -- All digits have been increased by 2, so compensate by adding p.
        let base := (u*(x+p*d+9*p*f) + a.shift + p + 3*P/2) % P
        [base, base+P, base+2*P].filter (retain a i)

private def uniqueSorted (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x =>
    match acc with
    | [] => [x]
    | y::_ => if x==y then acc else x::acc) []

def Row.elements (a : Row) : List Nat :=
  uniqueSorted ((raw a).mergeSort (· ≤ ·))

def Row.check (a : Row) : Bool :=
  if a.caps.isEmpty then
    folds (6*a.P) a.lo a.hi a.elements
  else
    windowCheck (6*a.P) a.lo a.hi (3*a.P - 1 - (a.hi-1)/2) a.elements a.caps

theorem Row.sound (a : Row) (checked : a.check = true) (m : Nat)
    (hm : 0 < m) (hl : a.lo ≤ m) (hh : m ≤ a.hi) : Ruzsa.Good m := by
  unfold check at checked
  split at checked
  · exact folds_sound checked m hl hh
  · exact (windowCheck_sound checked).good hm hl hh

/-- Integer coverage and the finite tests can be checked separately so a
large calculation may be split into independently compiled batches. -/
def chain : Nat → Nat → List Row → Bool
  | L,U,[] => decide (U < L)
  | L,U,r::rs => decide (L = r.lo ∧ r.lo ≤ r.hi) && chain (r.hi+1) U rs

theorem chain_sound (rows : List Row) (L U : Nat)
    (connect : chain L U rows = true) (checks : rows.all Row.check = true)
    (m : Nat) (hm : 0 < m) (lo : L ≤ m) (hi : m ≤ U) : Ruzsa.Good m := by
  induction rows generalizing L with
  | nil =>
    simp [chain] at connect
    omega
  | cons r rs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at connect
    simp only [List.all_cons, Bool.and_eq_true] at checks
    by_cases h : m ≤ r.hi
    · exact r.sound checks.1 m hm (by rw [← connect.1.1]; exact lo) h
    · exact ih _ connect.2 checks.2 (by omega)

end Ruzsa.Bridge
