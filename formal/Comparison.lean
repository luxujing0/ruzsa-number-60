import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# A comparison between consecutive Ruzsa numbers

The shifted-set construction is from Yuchen Ding, Huixi Li, Junfeng Li,
Wei Niu and Xiamiao Zhao, *Adjacent comparison bounds and extremal sets
for Ruzsa numbers*, arXiv:2606.11069v1, Lemma 3.2.

The proof below uses four images of old representation sets to cover the
new ordered pairs. No injectivity or disjointness of these images is needed.
The comparison itself is independent of any uniform bound.
-/

namespace Ruzsa

def Feasible (m r : ℕ) : Prop :=
  ∃ A : Finset (ZMod m), ∀ t : ZMod m,
    1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
    ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ r

noncomputable def number (m : ℕ) : ℕ := sInf {r | Feasible m r}

theorem number_le_of_feasible {m r : ℕ} (h : Feasible m r) : number m ≤ r :=
  Nat.sInf_le (s := {r | Feasible m r}) h

theorem feasible_number (m : ℕ) (hm : 0 < m) : Feasible m (number m) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply Nat.sInf_mem (s := {r | Feasible m r})
  let A : Finset (ZMod m) := Finset.univ
  refine ⟨(A ×ˢ A).card, A, fun t => ⟨?_, Finset.card_filter_le _ _⟩⟩
  exact Finset.card_pos.mpr ⟨(t,0), by simp [A]⟩

namespace Adjacent

/-- For n=q+e, keep a and allow the additional element a+e above the threshold. -/
def allowed (n e a d : ℤ) : Prop :=
  d = 0 ∨ (d = e ∧ n - 2*e ≤ 2*a)

/-- A sum of representatives from [0,n] has at most three possible lifts. -/
def lifts (n z t : ℤ) : Prop := z = t ∨ z = t+n ∨ z = t+2*n

def single (n e a : ℤ) : ℤ × ℤ :=
  if n-2*e ≤ 2*a then (e,0) else (0,e)

/-- First image, at old sum t. -/
def d₀ (n e t a b : ℤ) : ℤ × ℤ :=
  if a+b=t then (0,0) else single n e a

/-- Second image, with its source sum adjusted at the two exceptional targets. -/
def source₁ (n e t : ℤ) : ℤ :=
  if e=1 ∧ t=n-1 then t-1 else if e = -1 ∧ t=0 then -2 else t

def d₁ (e t : ℤ) : ℤ × ℤ :=
  if e = -1 ∧ t = 0 then (0,0) else (0,e)

/-- Fourth image, at old sum t-e. The third image at t+e needs no shift. -/
def d₃ (n e t a b : ℤ) : ℤ × ℤ :=
  if a+b=t-e then single n e a else (e,e)

/-- Every ordered pair of shifts can be recovered by one of the four maps.
This includes the end cases e=1,t=n-1 and e=-1,t=0. -/
theorem four_images {q n e t a b d f : ℤ} (hq : 0 < q) (hn : 0 < n)
    (he : e = 1 ∨ e = -1) (hne : n = q+e)
    (ht : 0 ≤ t ∧ t < n) (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q)
    (hd : allowed n e a d) (hf : allowed n e b f)
    (hz : lifts n (a+d+(b+f)) t) :
    (lifts q (a+b) t ∧ (d,f) = d₀ n e t a b) ∨
    (lifts q (a+b) (source₁ n e t) ∧ (d,f) = d₁ e t) ∨
    (lifts q (a+b) (t+e) ∧ (d,f) = (0,0)) ∨
    (lifts q (a+b) (t-e) ∧ (d,f) = d₃ n e t a b) := by
  rcases hd with hd | ⟨hd,ha'⟩ <;> rcases hf with hf | ⟨hf,hb'⟩ <;> subst d <;> subst f
  · rcases hz with hz | hz | hz
    · left
      exact ⟨Or.inl (by omega), by rw [d₀,ite_eq_left (by omega)]⟩
    · exact Or.inr (.inr (.inl ⟨.inr (.inl (by omega)),rfl⟩))
    · have h : e = -1 ∧ t=0 := by omega
      right; left
      rw [source₁,ite_eq_right (by omega),ite_eq_left h,d₁,ite_eq_left h]
      exact ⟨.inr (.inr (by omega)),rfl⟩
  · rcases hz with hz | hz | hz
    · by_cases h : e=1 ∧ t=n-1
      · right; left
        rw [source₁,ite_eq_left h,d₁,ite_eq_right (by omega)]
        exact ⟨.inl (by omega),rfl⟩
      · right; right; right
        rw [d₃,ite_eq_left (by omega),single,ite_eq_right (by omega)]
        exact ⟨.inl (by omega),rfl⟩
    · by_cases h : e = -1 ∧ t=0
      · left
        rw [d₀,ite_eq_right (by omega),single,ite_eq_right (by omega)]
        exact ⟨.inr (.inl (by omega)),rfl⟩
      · right; left
        rw [source₁,ite_eq_right (by omega),ite_eq_right h,d₁,ite_eq_right h]
        exact ⟨.inr (.inl (by omega)),rfl⟩
    · omega
  · rcases hz with hz | hz | hz
    · right; right; right
      rw [d₃,ite_eq_left (by omega),single,ite_eq_left ha']
      exact ⟨.inl (by omega),rfl⟩
    · left
      rw [d₀,ite_eq_right (by omega),single,ite_eq_left ha']
      exact ⟨.inr (.inl (by omega)),rfl⟩
    · omega
  · rcases hz with hz | hz | hz
    · omega
    · right; right; right
      rw [d₃,ite_eq_right (by omega)]
      exact ⟨.inr (.inl (by omega)),rfl⟩
    · omega



variable {q n : ℕ}

theorem cast_lifts {z t : ℤ} (h : lifts n z t) : (z : ZMod n) = (t : ZMod n) := by
  rcases h with h|h|h <;> rw [h] <;> simp

theorem of_cast [NeZero n] {z : ℤ} {t : ZMod n}
    (hz : 0 ≤ z ∧ z ≤ 2*(n:ℤ)) (h : (z : ZMod n) = t) : lifts n z t.val := by
  have aux (a : ℤ) (ha : 0 ≤ a ∧ a < n) (he : (a : ZMod n) = t) : a = (t.val:ℤ) := by
    rw [← he, ZMod.val_intCast, Int.emod_eq_of_lt ha.1 ha.2]
  have hn : 0 < n := NeZero.pos _
  by_cases hl : z < n
  · exact Or.inl (aux _ ⟨hz.1,hl⟩ h)
  by_cases hm : z < 2*(n:ℤ)
  · have e := aux (z-n) (by omega) (by simp [h])
    exact Or.inr (.inl (by omega))
  · have e := aux (z-2*n) (by omega) (by simp [h])
    exact Or.inr (.inr (by omega))

def source (q n e t : ℤ) : ℤ :=
  if (e=1 ∧ t=n-1) ∨ (e = -1 ∧ t=0) then q-1 else t

/-- Either no shift or a single allowed shift provides coverage. -/
theorem cover_int {q n e t a b : ℤ} (hq : 0 < q) (hn : 0 < n)
    (he : e = 1 ∨ e = -1) (hne : n = q+e)
    (ht : 0 ≤ t ∧ t < n) (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q)
    (hr : a+b = source q n e t ∨ a+b = source q n e t + q) :
    ∃ d f : ℤ, allowed n e a d ∧ allowed n e b f ∧ lifts n (a+d+(b+f)) t := by
  have cases : (a+b = t ∨ a+b = t+n) ∨
      ((a+b+e = t ∨ a+b+e = t+n) ∧ (n-2*e ≤ 2*a ∨ n-2*e ≤ 2*b)) := by
    unfold source at hr
    split at hr <;> omega
  rcases cases with h|⟨h,h₁|h₂⟩
  · exact ⟨0,0,.inl rfl,.inl rfl,by unfold lifts; omega⟩
  · exact ⟨e,0,.inr ⟨rfl,h₁⟩,.inl rfl,by unfold lifts; omega⟩
  · exact ⟨0,e,.inl rfl,.inr ⟨rfl,h₂⟩,by unfold lifts; omega⟩

def reps (A : Finset (ZMod q)) (t : ZMod q) : Finset (ZMod q × ZMod q) :=
  (A ×ˢ A).filter (fun z => z.1 + z.2 = t)

theorem mem_reps {A : Finset (ZMod q)} {a b t : ZMod q} :
    (a,b) ∈ reps A t ↔ (a ∈ A ∧ b ∈ A) ∧ a+b=t := by
  simp only [reps,Finset.mem_filter,Finset.mem_product]

noncomputable def shifted (n : ℕ) [NeZero n] (e : ℤ) (A : Finset (ZMod q)) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun w =>
    ∃ a ∈ A, ∃ d : ℤ, allowed n e a.val d ∧ (((a.val:ℤ)+d : ℤ) : ZMod n) = w

theorem mem_shifted [NeZero n] {A : Finset (ZMod q)} {e : ℤ} {w : ZMod n} :
    w ∈ shifted n e A ↔
      ∃ a ∈ A, ∃ d : ℤ, allowed n e a.val d ∧ (((a.val:ℤ)+d : ℤ) : ZMod n) = w := by
  classical
  simp [shifted]

theorem shifted_covers [NeZero n] [NeZero q] (A : Finset (ZMod q))
    (hc : ∀ t, 1 ≤ (reps A t).card) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hne : (n:ℤ) = q+e) (t : ZMod n) : 1 ≤ (reps (shifted n e A) t).card := by
  have hq : 0 < q := NeZero.pos _
  have hn : 0 < n := NeZero.pos _
  have ht := t.val_lt
  let u := source q n e t.val
  have hu : 0 ≤ u ∧ u < q := by unfold u source; split <;> omega
  obtain ⟨⟨a,b⟩,hab⟩ := Finset.card_pos.mp (hc (u : ZMod q))
  obtain ⟨⟨ha,hb⟩,hs⟩ := mem_reps.mp hab
  have hal := a.val_lt
  have hbl := b.val_lt
  have hc' : (((a.val:ℤ)+b.val : ℤ) : ZMod q) = (u : ZMod q) := by
    simpa only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using hs
  have hl := of_cast (by omega) hc'
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hu.1 hu.2] at hl
  unfold lifts at hl
  have hr : (a.val:ℤ)+b.val = u ∨ (a.val:ℤ)+b.val = u+q := by omega
  obtain ⟨d,f,hd,hf,hz⟩ := cover_int (by omega) (by omega) he hne (by omega)
    (by omega) (by omega) hr
  apply Finset.card_pos.mpr
  refine ⟨(_, _),mem_reps.mpr ⟨⟨mem_shifted.mpr ⟨a,ha,d,hd,rfl⟩,
    mem_shifted.mpr ⟨b,hb,f,hf,rfl⟩⟩,?_⟩⟩
  have h := cast_lifts (n := n) hz
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h


/-- Project each old ordered pair using shifts specified by an integer map. -/
def imageAt (n : ℕ) (A : Finset (ZMod q)) (u : ℤ) (D : ℤ → ℤ → ℤ × ℤ) :
    Finset (ZMod n × ZMod n) :=
  (reps A (u : ZMod q)).image fun z =>
    let d := D z.1.val z.2.val
    ((((z.1.val:ℤ)+d.1 : ℤ) : ZMod n), (((z.2.val:ℤ)+d.2 : ℤ) : ZMod n))

theorem mem_imageAt [NeZero q] {A : Finset (ZMod q)} {a b : ZMod q}
    (ha : a ∈ A) (hb : b ∈ A) {d f : ℤ} {x y : ZMod n}
    (hx : (((a.val:ℤ)+d : ℤ) : ZMod n) = x)
    (hy : (((b.val:ℤ)+f : ℤ) : ZMod n) = y)
    {u : ℤ} {D : ℤ → ℤ → ℤ × ℤ}
    (h : lifts q ((a.val:ℤ)+b.val) u ∧ (d,f) = D a.val b.val) :
    (x,y) ∈ imageAt n A u D := by
  have hs : a+b = (u : ZMod q) := by
    simpa only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using cast_lifts (n := q) h.1
  apply Finset.mem_image.mpr
  refine ⟨(a,b),mem_reps.mpr ⟨⟨ha,hb⟩,hs⟩,?_⟩
  dsimp only
  rw [← h.2]
  exact Prod.ext hx hy

theorem shifted_upper [NeZero n] [NeZero q] (A : Finset (ZMod q)) (r : ℕ)
    (hc : ∀ t, (reps A t).card ≤ r) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hne : (n:ℤ) = q+e) (t : ZMod n) : (reps (shifted n e A) t).card ≤ 4*r := by
  have hq : 0 < q := NeZero.pos _
  have hn : 0 < n := NeZero.pos _
  have ht := t.val_lt
  let S₀ := imageAt n A t.val (d₀ n e t.val)
  let S₁ := imageAt n A (source₁ n e t.val) (fun _ _ => d₁ e t.val)
  let S₂ := imageAt n A (t.val+e) (fun _ _ => (0,0))
  let S₃ := imageAt n A (t.val-e) (d₃ n e t.val)
  have hsub : reps (shifted n e A) t ⊆ S₀ ∪ (S₁ ∪ (S₂ ∪ S₃)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,hs⟩ := mem_reps.mp hxy
    obtain ⟨a,ha,d,hd,hx⟩ := mem_shifted.mp hx
    obtain ⟨b,hb,f,hf,hy⟩ := mem_shifted.mp hy
    have hal := a.val_lt
    have hbl := b.val_lt
    have hc' : (((a.val:ℤ)+d+((b.val:ℤ)+f) : ℤ) : ZMod n) = t := by
      rw [Int.cast_add, hx, hy, hs]
    have hz := of_cast (by unfold allowed at hd hf; omega) hc'
    simp only [Finset.mem_union]
    rcases four_images (by omega) (by omega) he hne (by omega) (by omega) (by omega)
        hd hf hz with h|h|h|h
    · exact .inl (mem_imageAt ha hb hx hy (D := d₀ n e t.val) h)
    · exact .inr (.inl (mem_imageAt ha hb hx hy (D := fun _ _ => d₁ e t.val) h))
    · exact .inr (.inr (.inl (mem_imageAt ha hb hx hy (D := fun _ _ => (0,0)) h)))
    · exact .inr (.inr (.inr (mem_imageAt ha hb hx hy (D := d₃ n e t.val) h)))
  have hcard (u : ℤ) (D : ℤ → ℤ → ℤ × ℤ) : (imageAt n A u D).card ≤ r :=
    Finset.card_image_le.trans (hc _)
  have h₀ : S₀.card ≤ r := hcard _ _
  have h₁ : S₁.card ≤ r := hcard _ _
  have h₂ : S₂.card ≤ r := hcard _ _
  have h₃ : S₃.card ≤ r := hcard _ _
  have h := Finset.card_le_card hsub
  have h01 := Finset.card_union_le S₀ (S₁ ∪ (S₂ ∪ S₃))
  have h12 := Finset.card_union_le S₁ (S₂ ∪ S₃)
  have h23 := Finset.card_union_le S₂ S₃
  omega

end Adjacent

/-- Transport a witness in either direction to the neighboring modulus. -/
theorem Feasible.neighbor {q n r : ℕ} (H : Feasible q r) (hq : 0 < q) (hn : 0 < n)
    (h : q+1=n ∨ n+1=q) : Feasible n (4*r) := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨A,ha⟩ := H
  let e : ℤ := (n:ℤ)-q
  have he : e = 1 ∨ e = -1 := by unfold e; omega
  have hne : (n:ℤ) = q+e := by unfold e; omega
  exact ⟨Adjacent.shifted n e A,fun t =>
    ⟨Adjacent.shifted_covers A (fun u => (ha u).1) he hne t,
      Adjacent.shifted_upper A r (fun u => (ha u).2) he hne t⟩⟩

/-- Ding–Li–Li–Niu–Zhao, Lemma 3.2, including m=1. -/
theorem adjacent_comparison (m : ℕ) (hm : 0 < m) :
    number m ≤ 4 * number (m+1) ∧ number (m+1) ≤ 4 * number m := by
  exact ⟨number_le_of_feasible ((feasible_number (m+1) (by omega)).neighbor
      (by omega) hm (.inr rfl)),
    number_le_of_feasible ((feasible_number m hm).neighbor hm (by omega) (.inl rfl))⟩

/-- The quantitative consequence of a uniform ordered representation bound of 60. -/
theorem adjacent_of_uniform (H : ∀ m : ℕ, 0 < m → Feasible m 60)
    (m : ℕ) (hm : 0 < m) : |(number (m+1):ℤ) - number m| ≤ 45 := by
  have h := adjacent_comparison m hm
  have hu := number_le_of_feasible (H m hm)
  have hv := number_le_of_feasible (H (m+1) (by omega))
  rw [abs_le]
  omega

#print axioms Ruzsa.adjacent_comparison
#print axioms Ruzsa.adjacent_of_uniform

end Ruzsa
