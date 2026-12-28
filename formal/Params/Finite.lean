import Params.Arithmetic

/-!
# Compact interval certificates

The only source data are untrusted sequences of nonnegative integers.
The verifier computes both endpoints anew. A candidate is used only when
its prime, eligibility test, endpoint inequalities and adjacency all pass.
The two numerical evaluations are isolated in Params.Decisions.
-/
namespace Ruzsa.Params

/-- For p ≥ 100000 eligibility follows from the general square bound.
Otherwise we check a small nonresidue via Euler's criterion. -/
def eligible (p : ℕ) : Bool :=
  decide p.Prime && (decide (100000 ≤ p) ||
    [2,3,5,7,11].any fun a : ℕ =>
      decide (0 < a ∧ 264 * max 5 a + 4 ≤ p ∧ a^(p/2) % p ≠ 1))

/-- The validity of a candidate is checked independently of the list order. -/
structure Interval where
  lo : ℕ
  hi : ℕ
  valid : Bool

def advance (cur : ℕ) (r : Interval) : ℕ :=
  if r.valid = true ∧ r.lo ≤ cur + 1 then max cur r.hi else cur

def scan (decode : ℕ → Interval) (a : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun cur k => advance cur (decode k)) a

/-- If the scan advances from a to b, every integer in (a,b] is certified.
Invalid or redundant entries cannot make the verified range larger. -/
theorem scan_sound {P : ℕ → Prop} {decode : ℕ → Interval}
    (sound : ∀ k, (decode k).valid = true → ∀ m,
      (decode k).lo ≤ m → m ≤ (decode k).hi → P m)
    {xs : List ℕ} {a m : ℕ} (hl : a < m) (hu : m ≤ scan decode a xs) : P m := by
  induction xs generalizing a with
  | nil =>
    change m ≤ a at hu
    exact (not_lt_of_ge hu hl).elim
  | cons k ks ih =>
    change m ≤ scan decode (advance a (decode k)) ks at hu
    by_cases h : advance a (decode k) < m
    · exact ih h hu
    unfold advance at h
    split at h
    next ok => exact sound k ok.1 m (by omega) (by omega)
    next => omega

/-- The untrusted data use one decimal natural per line. -/
def readCodes (src : String) : List ℕ :=
  (src.splitOn "\n").filterMap fun s => s.trimAscii.toString.toNat?

/-- An integer code packs (p,d,V) as `(17*p+d)*18000+V`.
Its decoding need not be injective or surjective for soundness. -/
def middleInterval (k : ℕ) : Interval :=
  let p := k / 18000 / 17
  let d := k / 18000 % 17
  let V := k % 18000
  let j := 2*V + 1
  let Q := 9*p - d
  let lo := if 2*j ≤ 19*p then ((2*Q-1)*j-10*p+3)/4
            else ((15*Q+5)*j-195*p+29)/30
  let hi := if 2*j ≤ 19*p then ((2*Q-1)*j-2*p)/4
            else ((15*Q+5)*j-171*p)/30
  ⟨lo,hi,eligible p && decide (Fits lo p d V ∧ Fits hi p d V)⟩

def primeInterval (p : ℕ) : Interval :=
  let lo := (42030*p^2+999)/1000
  let hi := 42705*p^2/1000
  ⟨lo,hi,eligible p && decide (3299 ≤ p ∧ Band lo p ∧ Band hi p)⟩

def Candidate (m : ℕ) : Prop :=
  ∃ p d V : ℕ, eligible p = true ∧ Fits m p d V

theorem middle_sound (k : ℕ) (h : (middleInterval k).valid = true) (m : ℕ)
    (hl : (middleInterval k).lo ≤ m) (hu : m ≤ (middleInterval k).hi) :
    Candidate m := by
  simp only [middleInterval, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_,_,_,h.1,fits_between h.2.1 h.2.2 hl hu⟩

theorem prime_sound (p : ℕ) (h : (primeInterval p).valid = true) (m : ℕ)
    (hl : (primeInterval p).lo ≤ m) (hu : m ≤ (primeInterval p).hi) :
    Candidate m := by
  simp only [primeInterval, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 42030*p^2 ≤ 1000*(primeInterval p).lo := h.2.2.1.1
  have h2 : 1000*(primeInterval p).hi ≤ 42705*p^2 := h.2.2.2.2
  obtain ⟨d,V,hfit⟩ := band_parameters h.2.1 (m := m) (by unfold Band; omega)
  exact ⟨p,d,V,h.1,hfit⟩

def middleCodes : List ℕ := readCodes (include_str "Middle.txt")
def primeCodes : List ℕ := readCodes (include_str "Primes.txt")

/-- The two sufficient numerical inequalities for the interval scans. -/
structure Scans : Prop where
  middle : 457429345 ≤ scan middleInterval 100000000 middleCodes
  prime : 11194859520000000000 ≤ scan primeInterval 457429345 primeCodes

/-- The union of both finite certificates, through 9·4.745·(800³)². -/
theorem finite_parameters (checked : Scans) {m : ℕ} (hm : 100000000 < m) (hu : m ≤ 11194859520000000000) :
    Candidate m := by
  by_cases h : m ≤ 457429345
  · exact scan_sound middle_sound hm (le_trans h checked.middle)
  exact scan_sound prime_sound (lt_of_not_ge h) (le_trans hu checked.prime)

end Ruzsa.Params

