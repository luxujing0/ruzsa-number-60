import Roots.Roots
import Mathlib.Tactic.LinearCombination

/-! Section 4. Reflection across the vertex interchanges the two roots.
The two reflected roots cannot both use the restricted carry, even if they coincide. -/
namespace Ruzsa

variable {p n : ℕ} [Fact p.Prime]

/-- Actual root set for the two parabolas, with the same defining equation as counts. -/
def solns (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) : Finset (ZMod p) :=
  {x : ZMod p | (x - b * i.val)^2 / (A.a i : ZMod p) +
    (c - x - b * j.val)^2 / (A.a j : ZMod p) = Y}.toFinset

theorem card_solns (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) :
    (solns A b c Y i j).card = counts A b c Y i j := rfl

theorem counts_le_two (hp : p ≠ 2) (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) :
    counts A b c Y i j ≤ 2 := by
  have h := counts_eq hp A b c Y i j
  rw [← map_mul] at h
  have maxChar (d : ZMod p) : quadraticChar (ZMod p) d ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) d with e|e|e <;> omega
  have h' : (counts A b c Y i j : ℤ) ≤ 2 := by
    rw [h]
    apply le_trans _ (show (1:ℤ)+1 ≤ 2 by decide)
    exact add_le_add (maxChar _) le_rfl
  omega

/-- The low-coordinate carry is the restricted one in the two boundary modes.
For negative s the strict comparison excludes the endpoint p+s. -/
def rare (s : ℤ) (x : ZMod p) : Prop :=
  if 0 ≤ s then (x.val : ℤ) ≤ s else (p:ℤ)+s < (x.val:ℤ)

instance rareDecidable (s : ℤ) (x : ZMod p) : Decidable (rare s x) := by
  unfold rare
  infer_instance

/-- Exchanging the two low coordinates preserves the carry. -/
theorem rare_partner (s : ℤ) (x : ZMod p) (hs : -(p:ℤ) < s ∧ s < p) :
    rare s ((s : ZMod p) - x) ↔ rare s x := by
  have go (z : ZMod p) (hz : rare s z) : rare s ((s : ZMod p) - z) := by
    have hzlt := z.val_lt
    by_cases he : 0 ≤ s
    · rw [rare, ite_eq_left he] at hz ⊢
      have e : (s : ZMod p) - z = ((s - z.val : ℤ) : ZMod p) := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [rare, ite_eq_right he] at hz ⊢
      have e : (s : ZMod p) - z = ((s - z.val + 2*p : ℤ) : ZMod p) := by
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
      rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  exact ⟨fun h => by simpa only [sub_sub_cancel] using go _ h, go x⟩

/-- Signed representatives of a restricted carry lie between 0 and s. -/
theorem rare_lift {s : ℤ} {x : ZMod p} (hx : rare s x) :
    ∃ u : ℤ, (u : ZMod p) = x ∧ min 0 s ≤ u ∧ u ≤ max 0 s := by
  have hlt := x.val_lt
  by_cases h : 0 ≤ s
  · rw [rare, ite_eq_left h] at hx
    exact ⟨x.val, by simp, by omega, by omega⟩
  · rw [rare, ite_eq_right h] at hx
    exact ⟨(x.val : ℤ)-p, by simp, by omega, by omega⟩

/-- The two coefficients of a_i and a_j have total absolute value 2 |s|. -/
theorem carry_bound (a d u v s : ℤ) (N : ℕ)
    (ha : a.natAbs ≤ N) (hd : d.natAbs ≤ N) (hs : -33 ≤ s ∧ s ≤ 33)
    (hu : min 0 s ≤ u ∧ u ≤ max 0 s) (hv : min 0 s ≤ v ∧ v ≤ max 0 s) :
    |(a+d)*(u+v) - 2*a*s| ≤ 66*(N:ℤ) := by
  have h1 : |a| ≤ (N:ℤ) := abs_le.mpr (by omega)
  have h2 : |d| ≤ (N:ℤ) := abs_le.mpr (by omega)
  have h3 : |u+v-2*s| + |u+v| ≤ 66 := by
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  calc
    _ = |a*(u+v-2*s) + d*(u+v)| := by congr 1; ring
    _ ≤ |a*(u+v-2*s)| + |d*(u+v)| := abs_add_le _ _
    _ = |a| * |u+v-2*s| + |d| * |u+v| := by rw [abs_mul, abs_mul]
    _ ≤ (N:ℤ) * |u+v-2*s| + (N:ℤ) * |u+v| :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = (|u+v-2*s| + |u+v|) * (N:ℤ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by omega)

/-- Integer separation of the small left side from the quarter-period right side. -/
theorem quarter_separation {N : ℕ} (hp : 264 * N + 4 ≤ p)
    (i j : Fin 4) (hij : i ≠ j) (L : ℤ) (hL : |L| ≤ 66*(N:ℤ)) :
    (L : ZMod p) ≠ (((p+1)/4 : ℕ) : ZMod p) * ((i.val : ZMod p) - j.val) := by
  rw [abs_le] at hL
  have ht : (p:ℤ) - 2 ≤ 4 * (((p+1)/4 : ℕ) : ℤ) ∧
      4 * (((p+1)/4 : ℕ) : ℤ) ≤ (p:ℤ) + 1 := by omega
  have hk : (i.val:ℤ) - j.val = -3 ∨ (i.val:ℤ) - j.val = -2 ∨
      (i.val:ℤ) - j.val = -1 ∨ (i.val:ℤ) - j.val = 1 ∨
      (i.val:ℤ) - j.val = 2 ∨ (i.val:ℤ) - j.val = 3 := by omega
  let D := L - (((p+1)/4 : ℕ) : ℤ) * ((i.val : ℤ) - j.val)
  have hd : D ≠ 0 ∧ D.natAbs < p := by
    unfold D
    rcases hk with h|h|h|h|h|h <;> rw [h] <;> omega
  have h := nz_int (p := p) hd.1 hd.2
  simpa only [D, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_ne_zero] using h

end Ruzsa


namespace Ruzsa

variable {p n : ℕ} [Fact p.Prime]

/-- The center of the completed square, scaled by a_i+a_j. -/
def center (A : Coeffs p n) (b c : ZMod p) (i j : Fin 4) : ZMod p :=
  (A.a i : ZMod p)*c + b*(A.a 0 : ZMod p)*((i.val:ZMod p) - j.val)

/-- The arithmetic progression makes i a_j - j a_i independent of the step. -/
theorem Coeffs.cross (A : Coeffs p n) (i j : Fin 4) :
    (i.val : ZMod p) * (A.a j : ZMod p) - (j.val : ZMod p) * (A.a i : ZMod p) =
      (A.a 0 : ZMod p) * ((i.val:ZMod p) - j.val) := by
  have h : (i.val : ℤ) * A.a j - (j.val : ℤ) * A.a i =
      A.a 0 * ((i.val:ℤ) - j.val) := by
    rw [A.ap i, A.ap j]
    ring
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
    congrArg (fun k : ℤ => (k : ZMod p)) h

theorem mem_solns_square (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) (x : ZMod p) :
    x ∈ solns A b c Y i j ↔
    (((A.a i : ZMod p) + A.a j)*x - center A b c i j)^2 =
      (A.a i : ZMod p)*A.a j*
      (((A.a i : ZMod p)+A.a j)*Y - (c-b*i.val-b*j.val)^2) := by
  simp only [solns, Set.mem_toFinset, Set.mem_ofPred_eq]
  rw [square_iff (A.nz i) (A.nz j) (A.sum_ne i j)]
  have he : ((A.a i : ZMod p)+A.a j)*(x-b*i.val) -
        (A.a i : ZMod p)*(c-b*i.val-b*j.val) =
        ((A.a i : ZMod p)+A.a j)*x - center A b c i j := by
    unfold center
    rw [mul_assoc b, ← A.cross i j]
    ring
  rw [he]

/-- Reflection in the vertex gives a second solution, possibly the same one. -/
theorem reflected_soln (A : Coeffs p n) (b c Y : ZMod p) (i j : Fin 4) (x : ZMod p)
    (hx : x ∈ solns A b c Y i j) :
    ∃ y ∈ solns A b c Y i j,
      ((A.a i : ZMod p) + A.a j)*x - center A b c i j =
      -(((A.a i : ZMod p) + A.a j)*y - center A b c i j) := by
  let y := 2*center A b c i j / ((A.a i : ZMod p)+A.a j) - x
  have e : ((A.a i : ZMod p) + A.a j)*x - center A b c i j =
      -(((A.a i : ZMod p) + A.a j)*y - center A b c i j) := by
    unfold y
    rw [mul_sub, mul_div_cancel₀ _ (A.sum_ne i j)]
    ring
  refine ⟨y,?_,e⟩
  rw [mem_solns_square, e, neg_sq] at hx
  exact (mem_solns_square A b c Y i j y).mpr hx

/-- Formula (5) precludes two restricted carries even for a repeated root. -/
theorem no_rare_reflection (A : Coeffs p n) (b : ZMod p) (s : ℤ) (i j : Fin 4)
    (hij : i ≠ j) (hp : 264 * max 5 n + 4 ≤ p) (hs : -33 ≤ s ∧ s ≤ 33)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p))
    {x y : ZMod p} (hx : rare s x) (hy : rare s y)
    (he : ((A.a i : ZMod p) + A.a j)*x - center A b s i j =
      -(((A.a i : ZMod p) + A.a j)*y - center A b s i j)) : False := by
  obtain ⟨u,ex,hu⟩ := rare_lift hx
  obtain ⟨v,ey,hv⟩ := rare_lift hy
  have hL := carry_bound (A.a i) (A.a j) u v s _ (A.bound i) (A.bound j) hs hu hv
  apply quarter_separation hp i j hij _ hL
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ex, ey]
  rw [← hb]
  unfold center at he
  linear_combination he

/-- Section 4. At most one restricted root occurs. In the single-root case none occurs. -/
theorem restricted_carry (A : Coeffs p n) (b Y : ZMod p) (s : ℤ) (i j : Fin 4)
    (hij : i ≠ j) (hp : 264 * max 5 n + 4 ≤ p) (hs : -33 ≤ s ∧ s ≤ 33)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p)) :
    ((solns A b s Y i j).filter (rare s)).card ≤ 1 ∧
    (counts A b s Y i j = 1 → ((solns A b s Y i j).filter (rare s)).card = 0) := by
  constructor
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hrx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hry⟩ := Finset.mem_filter.mp hy
    rw [mem_solns_square] at hx hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with e|e
    · exact mul_left_cancel₀ (A.sum_ne i j) (sub_left_inj.mp e)
    · exact (no_rare_reflection A b s i j hij hp hs hb hrx hry e).elim
  · intro h
    rw [← card_solns] at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hrx
    obtain ⟨y,hy,e⟩ := reflected_soln A b s Y i j x hx
    have eq := Finset.card_le_one.mp h.le x hx y hy
    exact no_rare_reflection A b s i j hij hp hs hb hrx (eq ▸ hrx) e

end Ruzsa
