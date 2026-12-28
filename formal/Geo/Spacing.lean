import Geo.Window
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

namespace Ruzsa.Geo
abbrev Labels := Finset (ℤ × ℤ)

def Grid (S : Labels) (q : ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ k : ℤ, k ≠ 0 ∧ a.2-b.2 = q*k

theorem Grid.sub {S S' : Labels} {q : ℤ} (g : Grid S q) (h : S' ⊆ S) : Grid S' q :=
  fun a ha b hb => g a (h ha) b (h hb)

theorem Grid.span {S : Labels} {q : ℤ} (g : Grid S q) (hq : 0 < q) (hne : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ((S.card:ℤ)-1)*q ≤ b.2-a.2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image Prod.snd hne
    by_cases h : (S.erase a).Nonempty
    · have hs := Finset.erase_subset a S
      obtain ⟨b,hb,c,hc,hbc⟩ := ih _ (Finset.erase_ssubset ha) (g.sub hs) h
      refine ⟨a,ha,c,hs hc,?_⟩
      have hba := hmin b (hs hb)
      obtain ⟨k,hk,he⟩ := g b (hs hb) a ha (Finset.mem_erase.mp hb).1
      have hpos : 1 ≤ k := by
        by_contra hn
        have : q*k < 0 := mul_neg_of_pos_of_neg hq (by omega)
        omega
      have hsep : q ≤ b.2-a.2 := by rw [he]; simpa using mul_le_mul_of_nonneg_left hpos hq.le
      have hcard : (S.card:ℤ) = ((S.erase a).card:ℤ)+1 := by
        rw [Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr hne
        omega
      rw [hcard]
      linarith
    · refine ⟨a,ha,a,ha,?_⟩
      have : (S.erase a).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [Finset.card_erase_of_mem ha] at this
      have he : S.card = 1 := by have := Finset.card_pos.mpr hne; omega
      simp [he]

theorem Grid.span_of_lt {S : Labels} {q : ℤ} (g : Grid S q) (hq : 0 < q)
    {k : ℕ} (h : k < S.card) : ∃ a ∈ S, ∃ b ∈ S, (k:ℤ)*q ≤ b.2-a.2 := by
  obtain ⟨a,ha,b,hb,hc⟩ := g.span hq (Finset.card_pos.mp (by omega))
  exact ⟨a,ha,b,hb,le_trans (mul_le_mul_of_nonneg_right (by omega) hq.le) hc⟩

def shape (i j : ℕ) : List ℤ → Bool
  | [] | [_] => true
  | [a,b] => decide ((j < 2 ∨ 2 ≤ i) ∧ a%2 ≠ b%2)
  | [_,b,c] => decide (j < 2 ∧ b%2 ≠ c%2)
  | _ => false

set_option maxHeartbeats 2000000 in
private theorem small_shape :
    ∀ i j : Fin 4, i ≤ j → ∀ t : Fin 31, shape i j (choices i j (t.val:ℤ)) = true := by
  decide +kernel

theorem digit_bounds {i : ℕ} {a : ℤ} (ha : a ∈ digits i) : 0 ≤ a ∧ a ≤ 15 := by
  unfold digits at ha
  split at ha <;> simp at ha <;> omega

theorem choices_shape {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 3) (t : ℤ) :
    shape i j (choices i j t) = true := by
  by_cases h : 0 ≤ t ∧ t ≤ 30
  · have ht := small_shape ⟨i,by omega⟩ ⟨j,by omega⟩ (by exact hij) ⟨t.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg h.1] using ht
  · have e : choices i j t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hu,hv⟩ := List.mem_filter.mp ha
      have := digit_bounds hu
      have := digit_bounds (of_decide_eq_true hv)
      omega
    rw [e]; rfl

def Phases (S : Labels) (P a : ℤ) : Prop :=
  ∀ w ∈ S, ∃ k : ℤ, w.2 = a + P/2*w.1 + P*k

theorem Phases.one {S : Labels} {P a e : ℤ} (h : Phases S P a)
    (d : ∀ w ∈ S, w.1 = e) : Grid S P := by
  intro u hu v hv ne
  obtain ⟨k,hk⟩ := h _ hu
  obtain ⟨l,hl⟩ := h _ hv
  have he : u.1 = v.1 := (d _ hu).trans (d _ hv).symm
  rw [he] at hk
  refine ⟨k-l,?_,by rw [hk,hl]; ring⟩
  intro hh
  have : k = l := by omega
  rw [this] at hk
  exact ne (Prod.ext he (hk.trans hl.symm))

theorem Phases.two {S : Labels} {P a b c : ℤ} (h : Phases S P a)
    (hp : P % 2 = 0) (hne : b%2 ≠ c%2) (d : ∀ w ∈ S, w.1 = b ∨ w.1 = c) :
    Grid S (P/2) := by
  intro u hu v hv ne
  obtain ⟨k,hk⟩ := h _ hu
  obtain ⟨l,hl⟩ := h _ hv
  have he : u.2-v.2 = P/2*(u.1-v.1+2*(k-l)) := by
    have hP : P = P/2*2 := by omega
    rw [hk,hl]
    linear_combination (k-l)*hP
  refine ⟨_,?_,he⟩
  intro hh
  rw [hh,mul_zero] at he
  have hu' := d _ hu
  have hv' := d _ hv
  exact ne (Prod.ext (by omega) (by omega))

end Ruzsa.Geo

