import Params.Finite
import Params.Ray
import Roots.Roots

/-!
# The parameter theorem for every m > 10⁸

The analytic input is a theorem hypothesis. All finite certificates are
contained in `Params.Finite`. The least-nonresidue facts are in `Roots.Roots`.
-/
namespace Ruzsa.Params

private theorem eligible_large {p n : ℕ} [Fact p.Prime]
    (hp : 100000 ≤ p) (hn : LeastNR p n) :
    264 * max 5 n + 4 ≤ p := by
  by_cases h : n ≤ 300
  · omega
  have hsq := hn.square_bound
  have hmul := Nat.mul_le_mul_right (n-1) (show 299 ≤ n-1 by omega)
  rw [pow_two] at hsq
  omega

/-- A witness with a power distinct from 1 bounds the least nonresidue. -/
private theorem least_le_test {p n a : ℕ} [Fact p.Prime]
    (hn : LeastNR p n) (ha : 0 < a) (ht : a^(p/2) % p ≠ 1) :
    n ≤ a := by
  by_contra h
  have hs := hn.prior a ha (by omega)
  have he := legendreSym.eq_pow p (a : ℤ)
  rw [hs, Int.cast_one, Int.cast_natCast, ← Nat.cast_pow] at he
  have hv := congrArg (ZMod.val : ZMod p → ℕ) he
  rw [ZMod.val_one, ZMod.val_natCast] at hv
  exact ht hv.symm

theorem eligible_sound {p : ℕ} (he : eligible p = true) :
    ∃ hp : Fact p.Prime, ∃ n : ℕ, @LeastNR p n hp ∧ 264 * max 5 n + 4 ≤ p := by
  simp only [eligible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at he
  let hp : Fact p.Prime := ⟨he.1⟩
  have hne : p ≠ 2 := by
    rcases he.2 with h | ⟨a,_,ha⟩
    · omega
    · omega
  obtain ⟨n,hn⟩ := exists_leastNR hne
  refine ⟨hp,n,hn,?_⟩
  rcases he.2 with h | ⟨a,_,ha⟩
  · exact eligible_large h hn
  have hle := least_le_test hn ha.1 ha.2.2
  omega

def Selected (m : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : Fact p.Prime, ∃ n d V : ℕ,
    @LeastNR p n hp ∧ 264 * max 5 n + 4 ≤ p ∧ Fits m p d V

/-- No external gap hypothesis is needed in this explicit finite range. -/
theorem select_finite (checked : Scans) (m : ℕ) (hm : 100000000 < m) (hu : m ≤ 11194859520000000000) :
    Selected m := by
  obtain ⟨p,d,V,he,hfit⟩ := finite_parameters checked hm hu
  obtain ⟨hp,n,hn,hb⟩ := eligible_sound he
  exact ⟨p,hp,n,d,V,hn,hb,hfit⟩

/-- The tail is symbolic and uses no native computations from the two certificates. -/
theorem select_tail (gap : PrimeGap) (m : ℕ) (hm : 11194859520000000000 ≤ m) :
    Selected m := by
  obtain ⟨p,hp,hpl,hband⟩ := prime_for_band gap hm
  let hp' : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := exists_leastNR (p := p) (by omega)
  obtain ⟨d,V,hfit⟩ := band_parameters (by omega) hband
  exact ⟨p,hp',n,d,V,hn,eligible_large (by omega) hn,hfit⟩

/-- Section 7 with one explicit prime-interval hypothesis. -/
theorem select_parameters (checked : Scans) (gap : PrimeGap) (m : ℕ) (hm : 100000000 < m) :
    Selected m := by
  rcases le_total m 11194859520000000000 with h|h
  · exact select_finite checked m hm h
  exact select_tail gap m h

theorem select_parameters_of_cubes (checked : Scans)
    (cubes : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n^3 < p ∧ p < (n+1)^3)
    (m : ℕ) (hm : 100000000 < m) : Selected m :=
  select_parameters checked (gap_of_cubes cubes) m hm

theorem select_parameters_of_short_intervals (checked : Scans)
    (short : ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 1000*p ≤ 1001*x)
    (m : ℕ) (hm : 100000000 < m) : Selected m :=
  select_parameters checked (gap_of_short_intervals short) m hm

end Ruzsa.Params

