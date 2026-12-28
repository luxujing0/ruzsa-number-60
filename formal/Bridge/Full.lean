import Geo.Spacing

namespace Ruzsa.Geo

/-- For one phase the thresholds have step P, for two phases P/2. -/
private def step (P : ℤ) (n : ℕ) := if n=1 then P else P/2
private def nBoxes (i n : ℕ) := if n=1 then 3+i else 6+i
private def kth (i j n k : ℕ) : Code :=
  let e := (i:ℤ)+j
  box (12-4*e-(if n=1 then 4 else 2)*(k:ℤ)) e

private theorem specs_small {B : Bool} {i j n : ℕ} (hi : i ≤ j) (hj : j < 2)
    (hn : n=1 ∨ n=2) :
    specs B i j n = (List.range (nBoxes i n)).map (kth i j n) := by
  have hc : (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=1) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hn with rfl|rfl <;> rfl

private theorem vertical_three {B : Bool} {P G D : ℤ} {i j : ℕ} (hi : i ≤ j) (hj : j < 2) :
    vertical B P G i j 3 D = vertical B P G i j 1 D + vertical B P G i j 2 D := by
  have hc : (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=1) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [vertical, ← List.countP_eq_length_filter] <;>
    simp [specs, full, List.countP_cons] <;> omega

private theorem grid_bound {B : Bool} {x : Vec} (hx : Domain B x)
    (hp : x.p%8=0) (hg : x.g%8=0) {i j n : ℕ} (hij : i ≤ j) (hj : j < 2)
    (hn : n=1 ∨ n=2) {D : ℤ} {S : Labels} (grid : Grid S (step x.p n))
    (wins : ∀ w ∈ S, win x.p x.g i w.2 ∧ win x.p x.g j (D-w.2)) :
    S.card ≤ vertical B x.p x.g i j n D := by
  obtain ⟨hP,hl,hu⟩ := hx.g_bounds
  have hq : 0 < step x.p n := by unfold step; split <;> omega
  have hc : (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=1) := by omega
  have span : ∀ k : ℕ, k < S.card →
      (k:ℤ)*step x.p n < 2*rad x.p x.g i ∧
      (k:ℤ)*step x.p n + D < rad x.p x.g i + rad x.p x.g j ∧
      (k:ℤ)*step x.p n - D < rad x.p x.g i + rad x.p x.g j := by
    intro k hk
    obtain ⟨a,ha,b,hb,hsep⟩ := grid.span_of_lt hq hk
    have ha' := wins a ha
    have hb' := wins b hb
    simp only [win, abs_lt] at ha' hb'
    omega
  have hcard : S.card ≤ nBoxes i n := by
    by_contra! h
    have hv := (span _ h).1
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hn with rfl|rfl <;> simp [rad,nBoxes,step] at hv <;> omega
  have radii : 4*(rad x.p x.g i + rad x.p x.g j) =
      (12-4*((i:ℤ)+j))*x.p + ((i:ℤ)+j)*x.g := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rad] <;> omega
  have hstep : 4*step x.p n = (if n=1 then 4 else 2)*x.p := by
    unfold step
    split <;> omega
  have matched : ∀ k : ℕ, k < S.card → (kth i j n k).matches x.p x.g D = true := by
    intro k hk
    obtain ⟨_,h1,h2⟩ := span k hk
    have eq : (12-4*((i:ℤ)+j)-(if n=1 then 4 else 2)*(k:ℤ))*x.p + ((i:ℤ)+j)*x.g =
        4*(rad x.p x.g i + rad x.p x.g j - (k:ℤ)*step x.p n) := by
      linear_combination -radii + (k:ℤ)*hstep
    simp only [Code.matches,kth,box,decide_eq_true_eq,neg_mul]
    omega
  have hall : ((List.range S.card).map (kth i j n)).filter (Code.matches x.p x.g D) =
      (List.range S.card).map (kth i j n) := by
    apply List.filter_eq_self.mpr
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact matched k (List.mem_range.mp hk)
  have sub := ((List.range_sublist.mpr hcard).map (kth i j n)).filter (Code.matches x.p x.g D)
  rw [hall] at sub
  rw [vertical, specs_small hij hj hn]
  simpa only [List.length_map,List.length_range] using sub.length_le

theorem full_bound {B : Bool} {x : Vec} (hx : Domain B x) (hp : x.p%8=0) (hg : x.g%8=0)
    (i j : ℕ) (hij : i ≤ j) (hj : j < 2) (D t a : ℤ) (S : Labels)
    (h : ∀ w ∈ S, w.1 ∈ choices i j t ∧ (∃ k : ℤ, w.2 = a + x.p/2*w.1 + x.p*k) ∧
      win x.p x.g i w.2 ∧ win x.p x.g j (D-w.2)) :
    S.card ≤ vertical B x.p x.g i j (mult i j t) D := by
  have hs := choices_shape hij (by omega) t
  have hd : ∀ w ∈ S, w.1 ∈ choices i j t := fun w hw => (h w hw).1
  have phase : Phases S x.p a := fun w hw => (h w hw).2.1
  have wins : ∀ w ∈ S, win x.p x.g i w.2 ∧ win x.p x.g j (D-w.2) :=
    fun w hw => (h w hw).2.2
  unfold mult
  generalize choices i j t = ds at hs hd ⊢
  match ds with
  | [] =>
    have : S = ∅ := by ext q; simp; intro hq; simpa using hd q hq
    simp [this]
  | [u] =>
    exact grid_bound hx hp hg hij hj (.inl rfl)
      (phase.one (e:=u) (by simpa using hd)) wins
  | [v,w] =>
    have hvw : v%2 ≠ w%2 := by simpa [shape,hj] using hs
    exact grid_bound hx hp hg hij hj (.inr rfl)
      (phase.two (by omega) hvw (by simpa using hd)) wins
  | [u,v,w] =>
    have hvw : v%2 ≠ w%2 := by simpa [shape,hj] using hs
    let A := S.filter (fun q => q.1=u)
    let C := S.filter (fun q => ¬q.1=u)
    have left : A.card ≤ vertical B x.p x.g i j 1 D := by
      have ph : Phases A x.p a := fun q hq => phase q (Finset.mem_filter.mp hq).1
      exact grid_bound hx hp hg hij hj (.inl rfl)
        (ph.one (e:=u) (fun q hq => (Finset.mem_filter.mp hq).2))
        (fun q hq => wins q (Finset.mem_filter.mp hq).1)
    have right : C.card ≤ vertical B x.p x.g i j 2 D := by
      have ph : Phases C x.p a := fun q hq => phase q (Finset.mem_filter.mp hq).1
      have hc : ∀ q ∈ C, q.1=v ∨ q.1=w := by
        intro q hq
        obtain ⟨hm,hne⟩ := Finset.mem_filter.mp hq
        simpa [hne] using hd q hm
      exact grid_bound hx hp hg hij hj (.inr rfl)
        (ph.two (by omega) hvw hc) (fun q hq => wins q (Finset.mem_filter.mp hq).1)
    have total : A.card+C.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun q : ℤ × ℤ => q.1=u)
    change S.card ≤ vertical B x.p x.g i j 3 D
    rw [vertical_three hij hj, ← total]
    exact Nat.add_le_add left right
  | _::_::_::_::_ => simp [shape] at hs

end Ruzsa.Geo

