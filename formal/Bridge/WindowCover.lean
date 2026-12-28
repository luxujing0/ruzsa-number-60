import Geo.Window

namespace Ruzsa.Geo

/-- A residue of odd parity in the open interval of one even period
following an even left endpoint. -/
private theorem odd_translate (P a l : ℤ) (hP : 0 < P) (hP2 : P % 2 = 0)
    (ha : a % 2 = 1) (hl : l % 2 = 0) :
    ∃ k : ℤ, l < a+P*k ∧ a+P*k < l+P ∧ (a+P*k)%2 = 1 := by
  let k := -((a-l)/P)
  have hzero := Int.emod_nonneg (a-l) (show P ≠ 0 by omega)
  have hsmall := Int.emod_lt_of_pos (a-l) hP
  have heq : a+P*k = l + (a-l)%P := by
    have h := Int.emod_add_mul_ediv (a-l) P
    unfold k
    rw [mul_neg]
    omega
  have hodd : (a+P*k)%2 = 1 := by
    rw [Int.add_emod, Int.mul_emod, hP2, ha]
    simp
  exact ⟨k, by omega⟩

/-- For nonnegative displacement, first put the second term in its upper
end interval. If the first term is too negative, shifting it by three
periods puts it inside, and the second term moves to its lower end. -/
private theorem cover_nonneg (P A C D a : ℤ)
    (hP : 0 < P) (hP2 : P%2 = 0) (hA : 3*P ≤ 2*A) (hA2 : A%2=0)
    (hC : 3*P ≤ 2*C) (hC2 : C%2=0) (hc : C ≤ 2*P)
    (hd : 0 ≤ D) (hu : D ≤ A+C-P) (hd2 : D%2=0) (ha : a%2=1) :
    ∃ k : ℤ, |a+P*k| < A ∧ |D-(a+P*k)| < C ∧ C-P < |D-(a+P*k)| := by
  obtain ⟨k,hl,hh,hodd⟩ := odd_translate P a (D-C) hP hP2 ha (by omega)
  by_cases h : -A < a+P*k
  · refine ⟨k,?_⟩
    rw [abs_lt, abs_lt, lt_abs]
    omega
  · refine ⟨k+3,?_⟩
    rw [mul_add,abs_lt,abs_lt,lt_abs]
    omega

theorem cover_window {B : Bool} {x : Vec} (hx : Domain B x)
    (hp : x.p % 8 = 0) (hg : x.g % 8 = 0)
    (i j : ℕ) (hij : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))
    (D a : ℤ) (hD : 2*|D| ≤ x.g) (hD' : D % 2 = 0) (ha : a % 2 = 1) :
    ∃ k : ℤ, win x.p x.g i (a + x.p*k) ∧ win x.p x.g j (D-(a+x.p*k)) := by
  obtain ⟨hP,hglo,hghi⟩ := hx.g_bounds
  let A := rad x.p x.g i
  let C := rad x.p x.g j
  have hw : 3*x.p ≤ 2*A ∧ A%2=0 ∧ 3*x.p ≤ 2*C ∧ C%2=0 ∧ C ≤ 2*x.p ∧
      x.g ≤ 2*(A+C-x.p) := by
    unfold A C rad
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp <;> omega
  obtain ⟨hA,hA2,hC,hC2,hc,hwidth⟩ := hw
  have hcover := cover_nonneg x.p A C
  have hi : i < 2 := by omega
  by_cases h : 0 ≤ D
  · rw [abs_of_nonneg h] at hD
    obtain ⟨k,h1,h2,h3⟩ := hcover D a hP (by omega) hA hA2 hC hC2 hc h (by omega) hD' ha
    exact ⟨k, ⟨h1,.inl hi⟩, ⟨h2,.inr h3⟩⟩
  · rw [abs_of_neg (by omega : D < 0)] at hD
    obtain ⟨k,h1,h2,h3⟩ := hcover (-D) (-a) hP (by omega) hA hA2 hC hC2 hc
      (by omega) (by omega) (by omega) (by omega)
    have hz : a+x.p*(-k) = -(-a+x.p*k) := by rw [mul_neg]; omega
    have hy : D-(a+x.p*(-k)) = -(-D-(-a+x.p*k)) := by omega
    refine ⟨-k, ⟨?_,.inl hi⟩, ⟨?_,.inr ?_⟩⟩
    · rw [hz, abs_neg]; exact h1
    · rw [hy, abs_neg]; exact h2
    · rw [hy, abs_neg]; exact h3

end Ruzsa.Geo

