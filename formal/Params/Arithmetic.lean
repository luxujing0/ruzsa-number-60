import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selecting the lattice parameters

The statement `Fits` uses the two rows of §7 with no rounding:
`j = 2V+1`, `Q = 9p-d`. All comparisons are integer comparisons.
The proof of (8) below uses just two bands, with explicit chains of
respectively six and eight translated intervals.
-/
namespace Ruzsa.Params

def FitsZ (m p d V : ℤ) : Prop :=
  let j := 2 * V + 1
  let Q := 9 * p - d
  d ≤ 16 ∧
    ((28*p ≤ 3*j ∧ 2*j ≤ 19*p ∧
      (2*Q-1)*j ≤ 4*m + 10*p ∧ 4*m + 2*p ≤ (2*Q-1)*j) ∨
     (48*p ≤ 5*j ∧ j ≤ 10*p ∧
      (15*Q+5)*j ≤ 30*m + 195*p ∧ 30*m + 171*p ≤ (15*Q+5)*j))

def Fits (m p d V : ℕ) : Prop := FitsZ m p d V

instance (m p d V : ℕ) : Decidable (Fits m p d V) := by
  unfold Fits FitsZ
  dsimp only
  infer_instance

theorem fits_between {l m u p d V : ℕ}
    (hl : Fits l p d V) (hu : Fits u p d V) (h : l ≤ m) (h' : m ≤ u) :
    Fits m p d V := by
  unfold Fits FitsZ at *
  dsimp only at *
  omega

/-- The prime's band (7), with all denominators cleared. -/
def Band (m p : ℕ) : Prop := 42030*p^2 ≤ 1000*m ∧ 1000*m ≤ 42705*p^2

instance (m p : ℕ) : Decidable (Band m p) := by unfold Band; infer_instance

/-- The chain checks cover every real location represented as `r/p`.
No assumption that the location itself is integral is made. -/
private theorem circle (p r a b : ℤ) (hr : 0 ≤ r) (hr' : r < 18000*p)
    (h : (a = 4670 ∧ b = 4684) ∨ (a = 4680 ∧ b = 4749)) :
    ∃ d k : ℤ, 0 ≤ d ∧ d ≤ 16 ∧
      (1000+(2*d+1)*b)*p ≤ r + 18000*k*p ∧
      r + 18000*k*p ≤ (5000+(2*d+1)*a)*p := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases h₁ : r ≤ 3730*p
    · exact ⟨9,5,by norm_num; omega⟩
    by_cases h₂ : r ≤ 5770*p
    · exact ⟨15,8,by norm_num; omega⟩
    by_cases h₃ : r ≤ 9670*p
    · exact ⟨0,0,by norm_num; omega⟩
    by_cases h₄ : r ≤ 13070*p
    · exact ⟨10,5,by norm_num; omega⟩
    by_cases h₅ : r ≤ 15110*p
    · exact ⟨16,8,by norm_num; omega⟩
    exact ⟨1,0,by norm_num; omega⟩
  · by_cases h₁ : r ≤ 2480*p
    · exact ⟨5,3,by norm_num; omega⟩
    by_cases h₂ : r ≤ 4640*p
    · exact ⟨11,6,by norm_num; omega⟩
    by_cases h₃ : r ≤ 6080*p
    · exact ⟨15,8,by norm_num; omega⟩
    by_cases h₄ : r ≤ 9680*p
    · exact ⟨0,0,by norm_num; omega⟩
    by_cases h₅ : r ≤ 11840*p
    · exact ⟨6,3,by norm_num; omega⟩
    by_cases h₆ : r ≤ 14000*p
    · exact ⟨12,6,by norm_num; omega⟩
    by_cases h₇ : r ≤ 15440*p
    · exact ⟨16,8,by norm_num; omega⟩
    exact ⟨1,0,by norm_num; omega⟩

set_option maxHeartbeats 1000000 in
private theorem band_parametersZ (m p : ℤ) (hp : 3299 ≤ p)
    (h₁ : 42030*p^2 ≤ 1000*m) (h₂ : 1000*m ≤ 42705*p^2) :
    ∃ d V : ℤ, 0 ≤ d ∧ 0 ≤ V ∧ FitsZ m p d V := by
  have hp0 : 0 < p := by omega
  obtain ⟨a,b,hab,hlo,hhi⟩ :
      ∃ a b : ℤ, ((a = 4670 ∧ b = 4684) ∨ (a = 4680 ∧ b = 4749)) ∧
        a*(9*p^2) ≤ 1000*m ∧ 1000*m ≤ (b-4)*(9*p^2) := by
    by_cases h : 1000*m ≤ 42120*p^2
    · exact ⟨4670,4684,Or.inl ⟨rfl,rfl⟩,by linarith only [h₁],by linarith only [h]⟩
    exact ⟨4680,4749,Or.inr ⟨rfl,rfl⟩,by linarith only [h],by linarith only [h₂]⟩
  let r := (9000*p - 2000*m) % (18000*p)
  let z := (9000*p - 2000*m) / (18000*p)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < 18000*p := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨d,k,hd₀,hd,hl,hu⟩ := circle p r a b hr hr' hab
  let V := k-z
  let j := 2*V + 1
  let s := r + 18000*k*p
  have he : r + 18000*p*z = 9000*p - 2000*m := Int.emod_add_mul_ediv _ _
  have hs : s = 9000*j*p - 2000*m := by
    dsimp only [s,j,V]
    linarith only [he]
  change (1000+(2*d+1)*b)*p ≤ s at hl
  change s ≤ (5000+(2*d+1)*a)*p at hu
  have hd' : 0 ≤ 2*d+1 := by omega
  have ha₁ : 4670 ≤ a := by omega
  have ha₂ : a ≤ 4745 := by omega
  have hb₁ : 0 ≤ b := by omega
  have hb₂ : b ≤ 4749 := by omega
  have hs₀ : 0 ≤ s := by
    linarith only [hl, hp0, mul_nonneg (mul_nonneg hd' hb₁) hp0.le]
  have hs₁ : s ≤ 162000*p := by
    have hle : (2*d+1)*a ≤ 33*4745 :=
      mul_le_mul (by omega) ha₂ (by omega) (by omega)
    linarith only [hu, hp0, mul_le_mul_of_nonneg_right hle hp0.le]
  have hs₂ : s ≤ 72*p^2 := by
    linarith only [hs₁, hp0, mul_le_mul_of_nonneg_right hp hp0.le]
  have jl : a*p ≤ 500*j := by
    apply le_of_mul_le_mul_right _ hp0
    linarith only [hs₀, hs, hlo]
  have ju : 500*j ≤ b*p := by
    apply le_of_mul_le_mul_right _ hp0
    linarith only [hs₂, hs, hhi]
  have hjl : 28*p ≤ 3*j := by
    linarith only [jl, hp0, mul_le_mul_of_nonneg_right ha₁ hp0.le]
  have hju : 2*j ≤ 19*p := by
    linarith only [ju, hp0, mul_le_mul_of_nonneg_right hb₂ hp0.le]
  have hV : 0 ≤ V := by dsimp only [j] at hjl; omega
  refine ⟨d,V,hd₀,hV,hd,Or.inl ⟨hjl,hju,?_,?_⟩⟩
  · change (2*(9*p-d)-1)*j ≤ 4*m + 10*p
    linarith only [hs, hu, mul_le_mul_of_nonneg_left jl hd']
  · change 4*m + 2*p ≤ (2*(9*p-d)-1)*j
    linarith only [hs, hl, mul_le_mul_of_nonneg_left ju hd']

/-- Every prime in the prescribed size band supplies valid d and V.
This part actually only uses the lower bound on p, not its primality. -/
theorem band_parameters {m p : ℕ} (hp : 3299 ≤ p) (h : Band m p) :
    ∃ d V : ℕ, Fits m p d V := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨d,V,hd,hV,hfit⟩ := band_parametersZ m p (by exact_mod_cast hp)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  refine ⟨d.toNat,V.toNat,?_⟩
  unfold Fits
  rwa [Int.toNat_of_nonneg hd, Int.toNat_of_nonneg hV]

end Ruzsa.Params

