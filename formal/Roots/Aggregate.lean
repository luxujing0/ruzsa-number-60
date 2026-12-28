import Roots.Carry
import Geo.Formula
import Mathlib.Algebra.BigOperators.Fin

/-!
Section 6. For one type pair, twice its actual contribution is bounded by
its root count times the score for two roots. This permits a direct application
of the complementary root identities, including the one-plus-one case.
-/
namespace Ruzsa

open Geo

variable {p n : ℕ} [Fact p.Prime]

def carry (s : ℤ) (x : ZMod p) : ℤ :=
  if x.val ≤ (s : ZMod p).val then 0 else 1

theorem carry_cases (s : ℤ) (x : ZMod p) : carry s x = 0 ∨ carry s x = 1 := by
  unfold carry
  split <;> simp

theorem carry_eq (s : ℤ) (x : ZMod p) :
    (x.val : ℤ) + (((s : ZMod p)-x).val : ℤ) =
      ((s:ZMod p).val : ℤ) + p * carry s x := by
  unfold carry
  split
  · next h => rw [ZMod.val_sub h, mul_zero]; omega
  · next h =>
      have ht : p ≤ x.val + ((s : ZMod p) - x).val := by
        by_contra! hl
        have hh := ZMod.val_add_of_lt hl
        rw [add_sub_cancel] at hh
        omega
      have he := ZMod.val_add_val_of_le ht
      rw [add_sub_cancel] at he
      rw [mul_one]
      omega

/-- Exact digit reduction for an unrestricted root near either carry boundary. -/
theorem ordinary_carry (s : ℤ) (x : ZMod p) (hs : -(p:ℤ) < s ∧ s < p)
    (hx : ¬ rare s x) :
    (0 ≤ s → carry s x = 1) ∧ (s < 0 → carry s x = 0) := by
  by_cases he : 0 ≤ s
  · have hval : ((s : ZMod p).val : ℤ) = s := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt he hs.2]
    rw [rare, ite_eq_left he] at hx
    rw [carry, ite_eq_right (by omega)]
    omega
  · have hval : ((s : ZMod p).val : ℤ) = p+s := by
      have hh : (s : ZMod p) = (((p:ℤ)+s : ℤ) : ZMod p) := by simp
      rw [hh, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [rare, ite_eq_right he] at hx
    rw [carry, ite_eq_left (by omega)]
    omega

/-- An unrestricted contribution is at most L, any contribution is at most M.
Unless both limits agree, at most half the roots can be restricted. -/
theorem sum_restricted {α : Type*} (S : Finset α) (R : α → Prop) [DecidablePred R]
    (f : α → ℕ) (M L : ℕ) (hle : L ≤ M)
    (hall : ∀ x, f x ≤ M) (ho : ∀ x, ¬ R x → f x ≤ L)
    (half : 2*(S.filter R).card ≤ S.card ∨ M = L) :
    2 * (∑ x ∈ S, f x) ≤ S.card * (M+L) := by
  let T := S.filter R
  let V := S.filter (fun x => ¬ R x)
  have part : T.card + V.card = S.card := by
    simpa [T,V] using Finset.sum_filter_add_sum_filter_not S R (fun _ => (1 : ℕ))
  have hT : (∑ x ∈ T, f x) ≤ T.card * M := by
    simpa using Finset.sum_le_card_nsmul T f M (fun x _ => hall x)
  have hV : (∑ x ∈ V, f x) ≤ V.card * L := by
    simpa using Finset.sum_le_card_nsmul V f L
      (fun x hx => ho x (Finset.mem_filter.mp hx).2)
  have hsum : (∑ x ∈ S, f x) ≤ T.card*M + V.card*L := by
    rw [← Finset.sum_filter_add_sum_filter_not S R f]
    exact add_le_add hT hV
  apply (Nat.mul_le_mul_left 2 hsum).trans
  rw [← part]
  rcases half with h|h
  · have ht : T.card ≤ V.card := by
      change 2 * T.card ≤ S.card at h
      omega
    nlinarith
  · rw [h]
    exact le_of_eq (by ring)

/-- The per-pair score already includes the reverse order for mixed types. -/
theorem pair_score (A : Coeffs p n) (b Y : ZMod p) (s : ℤ)
    (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p))
    (hs : -(p:ℤ) < s ∧ s < p) (i j : Fin 4) (f : ℤ → ℕ) :
    2 * (multiplier i.val j.val * (∑ x ∈ solns A b s Y i j, f (carry s x))) ≤
      counts A b s Y i j * weigh i.val j.val (f 0) (f 1) (mode s) := by
  let M := max (f 0) (f 1)
  let L := if i.val = j.val then M else if mode s = 1 then f 1 else
    if mode s = 2 then f 0 else M
  have hle : L ≤ M := by unfold L M; split_ifs <;> omega
  have hall (x : ZMod p) : f (carry s x) ≤ M := by
    unfold M
    rcases carry_cases s x with h|h <;> rw [h] <;> omega
  have ho (x : ZMod p) (hx : ¬ rare s x) : f (carry s x) ≤ L := by
    have hc := ordinary_carry s x hs hx
    unfold L
    split
    · exact hall x
    · split
      · next h =>
          unfold mode at h
          have he : 0 ≤ s := by split_ifs at h <;> omega
          rw [hc.1 he]
      · split
        · next h =>
            unfold mode at h
            have he : s < 0 := by split_ifs at h <;> omega
            rw [hc.2 he]
        · exact hall x
  have half : 2 * ((solns A b s Y i j).filter (rare s)).card ≤
      (solns A b s Y i j).card ∨ M = L := by
    by_cases hij : i = j
    · right; simp only [L,hij,ite_true]
    by_cases hnear : -33 ≤ s ∧ s ≤ 33
    · left
      obtain ⟨hr,h1⟩ := restricted_carry A b Y s i j hij hp hnear hb
      rw [← card_solns] at h1
      have hf := Finset.card_filter_le (solns A b s Y i j) (rare s)
      omega
    · right
      have hm : mode s = 0 ∨ mode s = 3 := by unfold mode; split_ifs <;> omega
      rcases hm with h|h <;> simp [L,h]
  have h := sum_restricted (solns A b s Y i j) (rare s) (fun x => f (carry s x))
    M L hle hall ho half
  rw [← card_solns]
  change _ ≤ _ * (multiplier i.val j.val * (M+L))
  rw [mul_left_comm 2, mul_left_comm (solns A b s Y i j).card]
  exact Nat.mul_le_mul_left _ h

end Ruzsa

namespace Ruzsa
open Geo
variable {p n : ℕ} [Fact p.Prime]

/-- The 1+1, 2+0 and 0+2 root distributions all cost at most the larger score. -/
theorem combine_complements {a b w v r t : ℕ} (h : 2*a ≤ r*w) (k : 2*b ≤ t*v)
    (hr : r + t = 2) : a + b ≤ max w v := by
  have h₁ := h.trans (Nat.mul_le_mul_left r (le_max_left w v))
  have h₂ := k.trans (Nat.mul_le_mul_left t (le_max_right w v))
  have sum := add_le_add h₁ h₂
  rw [← add_mul, hr] at sum
  omega

/-- Separate the purely combinatorial use of symmetry and complementary root counts. -/
theorem aggregate_scores (F C : Fin 4 → Fin 4 → ℕ) (W : ℕ → ℕ → ℕ)
    (symm : ∀ i j, F i j = F j i)
    (each : ∀ i j : Fin 4, i ≤ j →
      2 * (multiplier i.val j.val * F i j) ≤ C i j * W i.val j.val)
    (two : ∀ i j, C i j ≤ 2)
    (compl : C 0 2 + C 1 1 = 2 ∧ C 0 3 + C 1 2 = 2) :
    (∑ i, ∑ j, F i j) ≤ agg W := by
  have single (i j : Fin 4) (h : i ≤ j) : multiplier i.val j.val * F i j ≤ W i.val j.val := by
    have e := (each i j h).trans (Nat.mul_le_mul_right _ (two i j))
    omega
  have e00 : F 0 0 ≤ W 0 0 := by simpa [multiplier] using single 0 0 (by decide)
  have e01 : 2 * F 0 1 ≤ W 0 1 := by simpa [multiplier] using single 0 1 (by decide)
  have e13 : 2 * F 1 3 ≤ W 1 3 := by
    simpa [multiplier,show (3 : Fin 4).val = 3 by rfl] using single 1 3 (by decide)
  have e22 : F 2 2 ≤ W 2 2 := by simpa [multiplier] using single 2 2 (by decide)
  have e23 : 2 * F 2 3 ≤ W 2 3 := by
    simpa [multiplier,show (3 : Fin 4).val = 3 by rfl] using single 2 3 (by decide)
  have e33 : F 3 3 ≤ W 3 3 := by
    simpa [multiplier,show (3 : Fin 4).val = 3 by rfl] using single 3 3 (by decide)
  have e02 : 2 * F 0 2 + F 1 1 ≤ max (W 0 2) (W 1 1) := by
    simpa [multiplier] using combine_complements (each 0 2 (by decide)) (each 1 1 (by decide)) compl.1
  have e03 : 2 * F 0 3 + 2 * F 1 2 ≤ max (W 0 3) (W 1 2) := by
    simpa [multiplier,show (3 : Fin 4).val = 3 by rfl] using
      combine_complements (each 0 3 (by decide)) (each 1 2 (by decide)) compl.2
  simp only [Fin.sum_univ_four,agg]
  rw [symm 1 0, symm 2 0, symm 2 1, symm 3 0, symm 3 1, symm 3 2]
  omega

/-- Per-lift aggregation in Section 6. Here F is the number of actual labelled
ordered representations of each type, bounded root by root using Section 5. -/
theorem per_lift (A : Coeffs p n) (b Y : ZMod p) (s : ℤ)
    (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p))
    (hs : -(p:ℤ) < s ∧ s < p)
    (B : Bool) (P G J U u : ℤ) (F : Fin 4 → Fin 4 → ℕ)
    (symm : ∀ i j, F i j = F j i)
    (each : ∀ i j : Fin 4, i ≤ j → F i j ≤ ∑ x ∈ solns A b s Y i j,
      vertical B P G i.val j.val (mult i.val j.val (u - carry s x))
        (U-((i.val:ℤ)+j.val)*J)) :
    (∑ i, ∑ j, F i j) ≤ agg (scoreAt B P G J U u (mode s)) := by
  have hp' : p ≠ 2 := by omega
  refine aggregate_scores F (counts A b s Y) _ symm ?_ (counts_le_two hp' A b s Y)
    (complementary_counts hp' A b s Y)
  intro i j hij
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (each i j hij))).trans
  have e := pair_score A b Y s hp hb hs i j (fun q =>
    vertical B P G i.val j.val (mult i.val j.val (u-q)) (U-((i.val:ℤ)+j.val)*J))
  simpa only [scoreAt, sub_zero] using e

end Ruzsa
