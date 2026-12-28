import Reduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The precise input of the paper

This file proves the implication from the real-variable statement of
P. Dusart, arXiv:1002.0442, Proposition 6.8, p. 8. It does not postulate
that result. The full machine proof uses a different route to PrimeGap.
-/
namespace Ruzsa

def Dusart68 : Prop :=
  ∀ x : ℝ, 396738 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧
    (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

theorem ratio_of_dusart (h : Dusart68) {x : ℝ} (hx : 396738 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) < (1001 / 1000) * x := by
  obtain ⟨p, hp, hlow, hhigh⟩ := h x hx
  have hlog : 12 < Real.log x := by
    have hpow : (2 : ℝ) ^ 18 ≤ x := by norm_num; linarith
    have hlg := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlg
    norm_num at hlg
    linarith only [hlg, Real.log_two_gt_d9]
  have he : 1000 < 25 * Real.log x ^ 2 := by
    have ht := pow_le_pow_left₀ (by norm_num) hlog.le 2
    linarith only [ht]
  have hr : 1 / (25 * Real.log x ^ 2) < 1 / (1000 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) he
  have hx' : 0 < x := by linarith only [hx]
  refine ⟨p, hp, hlow, hhigh.trans_lt ?_⟩
  linarith only [mul_lt_mul_of_pos_left hr hx']

theorem gap_of_dusart (h : Dusart68) : Params.PrimeGap := by
  apply Params.gap_of_short_intervals
  intro x hx
  obtain ⟨p, hp, hlow, hhigh⟩ := ratio_of_dusart h (show 396738 ≤ (x : ℝ) by exact_mod_cast hx)
  have hu : (1000 : ℝ) * p ≤ 1001 * x := by linarith only [hhigh]
  exact ⟨p, hp, by exact_mod_cast hlow, by exact_mod_cast hu⟩

theorem uniform_60_of_checks_and_dusart (c : Checks) (h : Dusart68) (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  uniform_60_of_checks c (gap_of_dusart h) m hm

end Ruzsa
