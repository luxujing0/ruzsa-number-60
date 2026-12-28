import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Section 2 and equation (4) of the Ruzsa 60 manuscript.
The discriminant here is multiplied by a nonzero square to avoid divisions.
-/
namespace Ruzsa

variable {p n : ℕ} [Fact p.Prime]

/-- A least positive quadratic nonresidue. -/
structure LeastNR (p n : ℕ) [Fact p.Prime] : Prop where
  pos : 0 < n
  lt : n < p
  neg : legendreSym p n = -1
  prior : ∀ m : ℕ, 0 < m → m < n → legendreSym p m = 1

/-- The integer progression, with the bounds and signs used in the proof. -/
structure Coeffs (p n : ℕ) [Fact p.Prime] where
  a : Fin 4 → ℤ
  step : ℤ
  ap : ∀ i, a i = a 0 + (i.val : ℤ) * step
  bound : ∀ i, (a i).natAbs ≤ max 5 n
  nz : ∀ i, (a i : ZMod p) ≠ 0
  sum_ne : ∀ i j, (a i : ZMod p) + (a j : ZMod p) ≠ 0
  sign02 : quadraticChar (ZMod p) ((a 0 : ZMod p) * (a 2 : ZMod p)) = -1
  sign13 : quadraticChar (ZMod p) ((a 1 : ZMod p) * (a 3 : ZMod p)) = 1

/-- Number of possible first low coordinates, before the horizontal digit test. -/
def counts (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) : ℕ :=
  {x : ZMod p | (x - b * i.val)^2 / (A.a i : ZMod p) +
    (c - x - b * j.val)^2 / (A.a j : ZMod p) = Y}.toFinset.card

section Field
variable {K : Type*} [Field K]

/-- A denominator-free version of completing the square. -/
theorem square_iff {a d : K} (ha : a ≠ 0) (hd : d ≠ 0) (hs : a+d ≠ 0)
    (u v c Y x : K) :
    (x-u)^2 / a + (c-x-v)^2 / d = Y ↔
    ((a+d)*(x-u) - a*(c-u-v))^2 = a*d*((a+d)*Y - (c-u-v)^2) := by
  have ident : ((a+d)*(x-u) - a*(c-u-v))^2 - a*d*((a+d)*Y - (c-u-v)^2)
      = (a+d) * (a*d) * ((x-u)^2 / a + (c-x-v)^2 / d - Y) := by
    field_simp
    ring
  conv_rhs => rw [← sub_eq_zero, ident, mul_eq_zero, or_iff_right (mul_ne_zero hs (mul_ne_zero ha hd)), sub_eq_zero]

variable [Fintype K] [DecidableEq K]

/-- Count the affine quadratic roots by an explicit bijection with square roots. -/
theorem field_counts (hK : ringChar K ≠ 2) {a d : K}
    (ha : a ≠ 0) (hd : d ≠ 0) (hs : a+d ≠ 0) (u v c Y : K) :
    ({x : K | (x-u)^2 / a + (c-x-v)^2 / d = Y}.toFinset.card : ℤ) =
      quadraticChar K (a*d) * quadraticChar K ((a+d)*Y - (c-u-v)^2) + 1 := by
  rw [← map_mul, ← quadraticChar_card_sqrts hK]
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Finset.card_bijective (fun x => (a+d)*(x-u) - a*(c-u-v))
  · constructor
    · intro x y h
      exact sub_left_inj.mp (mul_left_cancel₀ hs (sub_left_inj.mp h))
    · intro z
      refine ⟨(z + a*(c-u-v))/(a+d) + u, ?_⟩
      dsimp only
      rw [add_sub_cancel_right, mul_div_cancel₀ _ hs, add_sub_cancel_right]
  · intro x
    simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using square_iff ha hd hs u v c Y x

end Field

theorem counts_eq (hp : p ≠ 2) (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) :
    (counts A b c Y i j : ℤ) =
      quadraticChar (ZMod p) ((A.a i : ZMod p) * (A.a j : ZMod p)) *
      quadraticChar (ZMod p) (((A.a i : ZMod p) + (A.a j : ZMod p))*Y -
        (c - b * i.val - b * j.val)^2) + 1 :=
  field_counts (ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hp) (A.nz i) (A.nz j)
    (A.sum_ne i j) _ _ _ _

/-- Both complementary sums in (4), with the diagonal counted once. -/
theorem complementary_counts (hp : p ≠ 2) (A : Coeffs p n) (b c Y : ZMod p) :
    counts A b c Y 0 2 + counts A b c Y 1 1 = 2 ∧
    counts A b c Y 0 3 + counts A b c Y 1 2 = 2 := by
  have val3 : (3 : Fin 4).val = 3 := rfl
  have h02 : A.a 0 + A.a 2 = A.a 1 + A.a 1 := by
    rw [A.ap 2, A.ap 1]
    norm_num
    ring
  have h03 : A.a 0 + A.a 3 = A.a 1 + A.a 2 := by
    rw [A.ap 3, A.ap 1, A.ap 2, val3]
    norm_num
    ring
  have t02 : (A.a 0 : ZMod p) + A.a 2 = (A.a 1 : ZMod p) + A.a 1 := by
    rw [← Int.cast_add, ← Int.cast_add, h02]
  have t03 : (A.a 0 : ZMod p) + A.a 3 = (A.a 1 : ZMod p) + A.a 2 := by
    rw [← Int.cast_add, ← Int.cast_add, h03]
  have u02 : c - b * (0 : Fin 4).val - b * (2 : Fin 4).val =
      c - b * (1 : Fin 4).val - b * (1 : Fin 4).val := by norm_num; ring
  have u03 : c - b * (0 : Fin 4).val - b * (3 : Fin 4).val =
      c - b * (1 : Fin 4).val - b * (2 : Fin 4).val := by rw [val3]; norm_num; ring
  have same : quadraticChar (ZMod p) ((A.a 1 : ZMod p) * A.a 1) = 1 := by
    rw [← pow_two, quadraticChar_sq_one' (A.nz 1)]
  have neg : quadraticChar (ZMod p) ((A.a 0 : ZMod p) * A.a 3) =
      -quadraticChar (ZMod p) ((A.a 1 : ZMod p) * A.a 2) := by
    have h := A.sign02
    have k := A.sign13
    rw [map_mul] at h k ⊢
    rw [map_mul]
    rcases quadraticChar_dichotomy (A.nz 0) with e0|e0 <;>
      rcases quadraticChar_dichotomy (A.nz 1) with e1|e1 <;>
      simp only [e0,e1,one_mul,neg_mul] at h k ⊢ <;> omega
  have first := counts_eq hp A b c Y 0 2
  have second := counts_eq hp A b c Y 1 1
  have third := counts_eq hp A b c Y 0 3
  have fourth := counts_eq hp A b c Y 1 2
  rw [t02, u02, A.sign02, neg_one_mul] at first
  rw [same, one_mul] at second
  rw [t03, u03, neg, neg_mul] at third
  omega

end Ruzsa

namespace Ruzsa
variable {p n : ℕ} [Fact p.Prime]

theorem nz_nat {k : ℕ} (h : 0 < k) (h' : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro H
  have H' := congrArg ZMod.val H
  rw [ZMod.val_natCast_of_lt h', ZMod.val_zero] at H'
  omega

theorem nz_int {k : ℤ} (h : k ≠ 0) (h' : k.natAbs < p) :
    (k : ZMod p) ≠ 0 := by
  intro H
  apply h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp H)
  simpa using h'

/-- Odd prime fields always have a least positive nonsquare representative. -/
theorem exists_leastNR (hp : p ≠ 2) : ∃ n, LeastNR p n := by
  have hex : ∃ k : ℕ, legendreSym p k = -1 := by
    obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (ne_of_eq_of_ne (ZMod.ringChar_zmod_n p) hp)
    exact ⟨x.val, by simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using hx⟩
  let k := Nat.find hex
  have hk : legendreSym p k = -1 := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hk
    norm_num at hk
  have hlt : k < p := by
    have heq : legendreSym p ((k : ZMod p).val) = -1 := by
      simpa only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val] using hk
    exact lt_of_le_of_lt (Nat.find_min' hex heq) (ZMod.val_lt _)
  refine ⟨k,hpos,hlt,hk,?_⟩
  intro m hm hm'
  have hnz : ((m : ℤ) : ZMod p) ≠ 0 := by
    simpa using nz_nat hm (hm'.trans hlt)
  exact (legendreSym.eq_one_or_neg_one p hnz).resolve_right (Nat.find_min hex hm')

theorem LeastNR.two_le (hn : LeastNR p n) : 2 ≤ n := by
  have h := hn.neg
  have e := hn.pos
  by_contra! h'
  rw [show n = 1 by omega] at h
  norm_num at h

/-- Integral form of n ≤ √p + 1, using the quotient and remainder of p by n. -/
theorem LeastNR.square_bound (hn : LeastNR p n) : (n-1)^2 ≤ p := by
  have hpos := hn.pos
  have hlt := hn.lt
  have ht := hn.two_le
  have hd := Nat.mod_add_div p n
  have hr := Nat.mod_lt p hpos
  have hr0 : p % n ≠ 0 := by
    intro h
    have hdiv := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  by_contra! hbad
  have hq : p / n + 1 < n := by
    by_contra! h
    have hm : (n-1)^2 ≤ n * (p / n) := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have h₁ := hn.prior (p/n+1) (Nat.succ_pos _) hq
  have h₂ := hn.prior (n-p%n) (by omega) (by omega)
  have he : n - p%n + p = n * (p/n+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcast := congrArg (fun k : ℕ => (k : ZMod p)) he
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero, Nat.cast_one] at hcast
  have hm := hn.neg
  simp only [legendreSym, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] at h₁ h₂ hm
  rw [hcast, map_mul, hm, h₁] at h₂
  norm_num at h₂

/-- Reduce the progression construction to small integer inequalities and two signs. -/
theorem Coeffs.of_four (hp : 2 * max 5 n < p) (x y z t : ℤ)
    (h₁ : x + z = 2*y) (h₂ : y + t = 2*z)
    (hx : x.natAbs ≤ max 5 n) (ht : t.natAbs ≤ max 5 n)
    (hn : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0 ∧ x+y ≠ 0 ∧ x+t ≠ 0 ∧ z+t ≠ 0)
    (h02 : legendreSym p x * legendreSym p z = -1)
    (h13 : legendreSym p y * legendreSym p t = 1) : Nonempty (Coeffs p n) := by
  let a : Fin 4 → ℤ := fun i => x + (i.val : ℤ) * (y-x)
  have a0 : a 0 = x := by norm_num [a]
  have a1 : a 1 = y := by norm_num [a]
  have a2 : a 2 = z := by norm_num [a]; omega
  have a3 : a 3 = t := by norm_num [a]; omega
  have cases4 : ∀ i : Fin 4, a i = x ∨ a i = y ∨ a i = z ∨ a i = t := by
    intro i
    fin_cases i
    · exact Or.inl a0
    · exact Or.inr (.inl a1)
    · exact Or.inr (.inr (.inl a2))
    · exact Or.inr (.inr (.inr a3))
  have bd : ∀ i, (a i).natAbs ≤ max 5 n := by
    intro i
    have := cases4 i
    omega
  refine ⟨⟨a,y-x,?_,bd,?_,?_,?_,?_⟩⟩
  · intro i
    rw [a0]
  · intro i
    have := cases4 i
    exact nz_int (by omega) (by have := bd i; omega)
  · intro i j
    rw [← Int.cast_add]
    have hi := cases4 i
    have hj := cases4 j
    exact nz_int (by omega) (by have := bd i; have := bd j; omega)
  · rw [a0, a2, map_mul]
    exact h02
  · rw [a1, a3, map_mul]
    exact h13

end Ruzsa

namespace Ruzsa
variable {p n : ℕ} [Fact p.Prime]

/-- The four cases of the coefficient table, reversed where necessary.
Only 2 max(5,n) < p is needed here. -/
theorem exists_coeffs (hn : LeastNR p n) (hp : 2 * max 5 n < p) :
    Nonempty (Coeffs p n) := by
  have nz2 : ((2 : ℤ) : ZMod p) ≠ 0 := nz_int (by decide) (by omega)
  have nz3 : ((3 : ℤ) : ZMod p) ≠ 0 := nz_int (by decide) (by omega)
  have nz5 : ((5 : ℤ) : ZMod p) ≠ 0 := nz_int (by decide) (by omega)
  have h4 : legendreSym p 4 = 1 := by
    rw [show (4 : ℤ) = 2^2 by decide]
    exact legendreSym.sq_one' p nz2
  by_cases hlarge : 5 ≤ n
  · have prior (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) : legendreSym p ((n : ℤ)-k) = 1 := by
      have he : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by omega
      rw [he]
      exact hn.prior _ (by omega) (by omega)
    have h1 : legendreSym p ((n : ℤ)-1) = 1 := by simpa using prior 1 (by decide) (by decide)
    have h2 : legendreSym p ((n : ℤ)-2) = 1 := by simpa using prior 2 (by decide) (by decide)
    have h3 : legendreSym p ((n : ℤ)-3) = 1 := by simpa using prior 3 (by decide) (by decide)
    refine Coeffs.of_four hp n (n-1 : ℤ) (n-2 : ℤ) (n-3 : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hn.neg, h2, mul_one]
    · rw [h1, h3, mul_one]
  have hneq : n ≠ 4 := by
    intro e
    have h := hn.neg
    rw [e] at h
    norm_num [h4] at h
  have hmin := hn.two_le
  rcases show n=3 ∨ n=2 by omega with e|e
  · have h2 : legendreSym p 2 = 1 := by simpa using hn.prior 2 (by decide) (by omega)
    have h3 : legendreSym p 3 = -1 := by simpa [e] using hn.neg
    refine Coeffs.of_four hp 1 2 3 4 (by decide) (by decide) (by omega) (by omega) (by decide) ?_ ?_
    · rw [legendreSym.at_one, h3, one_mul]
    · rw [h2, h4, one_mul]
  have h2 : legendreSym p 2 = -1 := by simpa [e] using hn.neg
  rcases legendreSym.eq_one_or_neg_one p nz3 with h3|h3
  · refine Coeffs.of_four hp 4 3 2 1 (by decide) (by decide) (by omega) (by omega) (by decide) ?_ ?_
    · rw [h4, h2, one_mul]
    · rw [h3, legendreSym.at_one, one_mul]
  rcases legendreSym.eq_one_or_neg_one p nz5 with h5|h5
  · have m2 : legendreSym p (-2) = -legendreSym p (-1) := by
      rw [show (-2 : ℤ) = (-1)*2 by decide, legendreSym.mul, h2, mul_neg_one]
    have m5 : legendreSym p (-5) = legendreSym p (-1) := by
      rw [show (-5 : ℤ) = (-1)*5 by decide, legendreSym.mul, h5, mul_one]
    rcases legendreSym.eq_one_or_neg_one p (a := -1) (by simp) with hm|hm
    · refine Coeffs.of_four hp 4 1 (-2) (-5) (by decide) (by decide) (by omega) (by omega) (by decide) ?_ ?_
      · rw [m2, hm, h4, one_mul]
      · rw [m5, hm, legendreSym.at_one, one_mul]
    · refine Coeffs.of_four hp (-5) (-2) 1 4 (by decide) (by decide) (by omega) (by omega) (by decide) ?_ ?_
      · rw [m5, hm, legendreSym.at_one, mul_one]
      · rw [m2, hm, h4, mul_one, neg_neg]
  · refine Coeffs.of_four hp 2 3 4 5 (by decide) (by decide) (by omega) (by omega) (by decide) ?_ ?_
    · rw [h2, h4, mul_one]
    · rw [h3, h5, neg_mul_neg, one_mul]

/-- A translation parameter exists for every progression used in the manuscript. -/
theorem exists_translation (A : Coeffs p n) (hp : 2 < p) :
    ∃ b : ZMod p, 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz_nat (k := 2) (by decide) hp
  exact ⟨_ / (2 * (A.a 0 : ZMod p)), mul_div_cancel₀ _ (mul_ne_zero h2 (A.nz 0))⟩

end Ruzsa

namespace Ruzsa
variable {p n : ℕ} [Fact p.Prime]

/-- The complete coefficient and complementary-root conclusion for every prime p > 10.
The larger numerical hypothesis in Section 1 is only used later for carry separation. -/
theorem section_two_three (hp : 10 < p) :
    ∃ n, LeastNR p n ∧ (n-1)^2 ≤ p ∧
      ∃ (A : Coeffs p n) (b : ZMod p),
        2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p) ∧
        ∀ c Y : ZMod p,
          counts A b c Y 0 2 + counts A b c Y 1 1 = 2 ∧
          counts A b c Y 0 3 + counts A b c Y 1 2 = 2 := by
  obtain ⟨n,hn⟩ := exists_leastNR (p := p) (by omega)
  have hsq := hn.square_bound
  have h : 2 * max 5 n < p := by
    by_cases he : n ≤ 5
    · omega
    have hmul : 3 * (n-1) ≤ (n-1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨A⟩ := exists_coeffs hn h
  obtain ⟨b,hb⟩ := exists_translation A (by omega)
  exact ⟨n,hn,hsq,A,b,hb,complementary_counts (by omega) A b⟩

end Ruzsa
