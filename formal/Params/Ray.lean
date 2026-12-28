import Params.Arithmetic
import Mathlib.Data.Nat.Find

/-!
# Large primes

The explicit assumption `PrimeGap` is weaker than either of two external
inputs. The reductions to it are proved here. No analytic theorem is
introduced as an axiom.
-/
namespace Ruzsa.Params

/-- A deliberately weak short-interval input on integers. -/
def PrimeGap : Prop :=
  ∀ x : ℕ, 512000000 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 10000*p ≤ 10076*x

/-- The integer form sufficient from Dusart, Proposition 6.8 (2010). -/
theorem gap_of_short_intervals
    (h : ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 1000*p ≤ 1001*x) :
    PrimeGap := by
  intro x hx
  obtain ⟨p,hp,h₁,h₂⟩ := h x (by omega)
  exact ⟨p,hp,h₁,by omega⟩

/-- Alternatively, take the next whole cubic interval. This interface
uses only natural numbers and matches the public prime-between-cubes statement. -/
theorem gap_of_cubes
    (h : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n^3 < p ∧ p < (n+1)^3) :
    PrimeGap := by
  intro x hx
  have hex : ∃ n : ℕ, x < n^3 :=
    ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  let a := Nat.find hex
  have ha : x < a^3 := Nat.find_spec hex
  have ha' : 801 ≤ a := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show a ≤ 800 by omega) 3
    omega
  have hprev : (a-1)^3 ≤ x :=
    le_of_not_gt (Nat.find_min hex (show a-1 < a by omega))
  obtain ⟨p,hp,hlo,hhi⟩ := h a (by omega)
  have hratio := Nat.pow_le_pow_left (show 800*(a+1) ≤ 802*(a-1) by omega) 3
  rw [mul_pow, mul_pow] at hratio
  refine ⟨p,hp,lt_trans ha hlo,?_⟩
  omega

/-- From the gap input to a prime in the required band. The cutoff
11194859520000000000 is exactly 9·4.745·(512000000)². -/
theorem prime_for_band (gap : PrimeGap) {m : ℕ}
    (hm : 11194859520000000000 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ 512000000 ≤ p ∧ Band m p := by
  let x := Nat.sqrt (1000*m / 42705)
  have hx : 512000000 ≤ x := by
    apply Nat.le_sqrt'.2
    omega
  have hs : x^2 ≤ 1000*m / 42705 := Nat.sqrt_le' _
  have ht : 1000*m / 42705 < (x+1)^2 := Nat.lt_succ_sqrt' _
  obtain ⟨p,hp,hlo,hhi⟩ := gap x hx
  have hratio := Nat.pow_le_pow_left hhi 2
  rw [mul_pow,mul_pow] at hratio
  have hsq := Nat.pow_le_pow_left (show x+1 ≤ p by omega) 2
  exact ⟨p,hp,by omega,by unfold Band; omega⟩

end Ruzsa.Params

