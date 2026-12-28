import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short prime interval from the large-x Schoenfeld estimate

We use the Chebyshev functions in Mathlib. Bounds below are deliberately
coarse. The fourth root t is at least 150 and log(t) ≤ 8t/150, so the
Schoenfeld error is smaller than x/500. The contribution from higher
prime powers is at most 3x/1000. Comparing theta at x and 10076x/10000
then gives the required natural prime.
-/
namespace Ruzsa.Params

open Real

private theorem log_fourth_root {x : ℝ} (hx : 512000000 ≤ x) :
    150 ≤ √(√x) ∧ log x ≤ (32/150)*√(√x) := by
  let s := √x
  let t := √s
  have hs₀ : 0 ≤ s := sqrt_nonneg _
  have ht₀ : 0 ≤ t := sqrt_nonneg _
  have hs₂ : s^2 = x := sq_sqrt (by linarith)
  have ht₂ : t^2 = s := sq_sqrt hs₀
  have hs : 22500 ≤ s := by
    by_contra! h
    have h' := mul_self_lt_mul_self hs₀ h
    linarith only [h',hs₂,hx]
  have ht : 150 ≤ t := by
    by_contra! h
    have h' := mul_self_lt_mul_self ht₀ h
    linarith only [h',ht₂,hs]
  have htpos : 0 < t := by linarith
  have h₁ : log 150 ≤ 8 := by
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h₃ := log_le_log (by norm_num : (0:ℝ) < 150)
      (by norm_num : (150:ℝ) ≤ 2^8)
    rw [log_pow] at h₃
    norm_num at h₃
    linarith only [h₂,h₃]
  have h₄ := log_le_sub_one_of_pos (show 0 < t/150 by positivity)
  rw [log_div htpos.ne' (by norm_num)] at h₄
  have hu : log t ≤ (8/150)*t := by linarith only [h₁,h₄,ht]
  have htt : t^4 = x := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,ht₂,hs₂]
  have hlog : log x = 4 * log t := by
    rw [← htt,log_pow]
    norm_num
  refine ⟨ht,?_⟩
  change log x ≤ (32/150)*t
  linarith only [hu,hlog]

private theorem real_errors {x : ℝ} (hx : 512000000 ≤ x) :
    √x * log x ^ 2 / (8 * π) < x/500 ∧ 2*√x*log x ≤ 3*x/1000 := by
  obtain ⟨ht,hl⟩ := log_fourth_root hx
  have hx₀ : 0 < x := by linarith
  have hs₀ := sqrt_nonneg x
  have ht₀ := sqrt_nonneg (√x)
  have hs₂ := sq_sqrt hx₀.le
  have ht₂ := sq_sqrt hs₀
  have hl₀ := log_nonneg (show 1 ≤ x by linarith)
  have hl₂ := pow_le_pow_left₀ hl₀ hl 2
  rw [mul_pow,ht₂] at hl₂
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have hπ := mul_lt_mul_of_pos_right Real.pi_gt_three hx₀
    have hmul := mul_le_mul_of_nonneg_left hl₂ hs₀
    linarith only [hmul,hπ,hs₂,hx₀]
  · have hmul := mul_le_mul_of_nonneg_right ht ht₀
    have hlog : log x ≤ (32/22500)*√x := by linarith only [hl,hmul,ht₂]
    linarith only [mul_le_mul_of_nonneg_left hlog hs₀,hs₂,hx₀]

theorem interval_from_schoenfeld
    (sch : ∀ x : ℝ, 30000 ≤ x →
      |Chebyshev.psi x - x| < √x * Real.log x ^ 2 / (8 * Real.pi))
    (n : ℕ) (hn : 512000000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 10000*p ≤ 10076*n := by
  let x := (n:ℝ)
  let y := 10076*x/10000
  have hx : 512000000 ≤ x := by unfold x; exact_mod_cast hn
  have hxy : x ≤ y := by unfold y; linarith only [hx]
  have hy : 512000000 ≤ y := hx.trans hxy
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := hx₀.trans hxy
  have hxerr := abs_lt.mp ((sch x (by linarith)).trans (real_errors hx).1)
  have hyerr := abs_lt.mp ((sch y (by linarith)).trans (real_errors hy).1)
  have hlo : Chebyshev.theta x < 1002*x/1000 := by
    linarith only [Chebyshev.theta_le_psi x,hxerr.2]
  have hhi : 995*y/1000 < Chebyshev.theta y := by
    have hpow := Chebyshev.psi_sub_theta_le (show 1 ≤ y by linarith)
    linarith only [hpow,(real_errors hy).2,hyerr.1]
  have hθ : Chebyshev.theta x < Chebyshev.theta y := by
    have hgap : 1002*x/1000 < 995*y/1000 := by unfold y; linarith only [hx]
    exact hlo.trans (hgap.trans hhi)
  by_contra hnone
  have eq : ((Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime) =
      ((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp,hpy⟩,hprime⟩
      have hpr := (Nat.le_floor_iff hy₀).mp hpy
      have hpn : p ≤ n := by
        by_contra! hnp
        have hsize : (10000:ℝ)*p ≤ 10076*(n:ℝ) := by
          dsimp only [y,x] at hpr
          linarith only [hpr]
        exact hnone ⟨p,hprime,hnp,by exact_mod_cast hsize⟩
      exact ⟨⟨hp,(Nat.le_floor_iff hx₀).mpr (by unfold x; exact_mod_cast hpn)⟩,hprime⟩
    · rintro ⟨⟨hp,hpx⟩,hprime⟩
      exact ⟨⟨hp,hpx.trans (Nat.floor_mono hxy)⟩,hprime⟩
  unfold Chebyshev.theta at hθ
  rw [eq] at hθ
  exact (lt_irrefl _ hθ)

end Ruzsa.Params

#print axioms Ruzsa.Params.interval_from_schoenfeld

