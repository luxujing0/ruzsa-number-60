import Geo.Formula
import Mathlib.Data.Finset.Card
namespace Ruzsa.Geo

/-- Half-width of the full interval, in units of 1/(48p). -/
def rad (P G : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 3*P/2 else if i = 1 then (2*P+G)/4 else (G-P)/2

/-- For the last two types retain only the two end intervals. -/
def win (P G : ℤ) (i : ℕ) (z : ℤ) : Prop :=
  |z| < rad P G i ∧ (i < 2 ∨ rad P G i - P < |z|)

instance (P G : ℤ) (i : ℕ) (z : ℤ) : Decidable (win P G i z) := by
  unfold win
  infer_instance

theorem Domain.g_bounds {B x} (hx : Domain B x) : 0 < x.p ∧ 14*x.p ≤ 3*x.g ∧ x.g ≤ 5*x.p := by
  cases B <;> simp [Domain] at hx <;> omega

theorem Domain.j_bounds {B x} (hx : Domain B x) : x.p ≤ 2*x.j ∧ 2*x.j ≤ 3*x.p := by
  cases B <;> simp [Domain] at hx <;> omega

theorem abs_win {B x i z} (hx : Domain B x) (h : win x.p x.g i z) :
    -2*x.p < z ∧ z < 2*x.p := by
  have hg := hx.g_bounds
  unfold win rad at h
  simp only [abs_lt] at h
  split_ifs at h <;> omega

/-- One root, with the first digit and first centred height as its labels. -/
def VerticalBound (B : Bool) (P G : ℤ) : Prop :=
  ∀ (i j : ℕ), i ≤ j → j ≤ 3 → ∀ (D t a : ℤ) (S : Finset (ℤ × ℤ)),
    (∀ w ∈ S, w.1 ∈ choices i j t ∧ (∃ k : ℤ, w.2 = a + P/2*w.1 + P*k) ∧
      win P G i w.2 ∧ win P G j (D-w.2)) →
    S.card ≤ vertical B P G i j (mult i j t) D

end Ruzsa.Geo

