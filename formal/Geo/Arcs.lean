import Geo.Ends
namespace Ruzsa.Geo

/-- Two translates of the same short interval. Their origins are
2R-P apart. The nearest multiple of the grid step is at least μ away. -/
theorem opposite {P R D q μ : ℤ} {S : Labels}
    (hp : 0 < P) (hd : 0 ≤ D) (hr : 2*P < 2*R) (hq : P ≤ 2*q)
    (hm : μ ≤ q) (sep : ∀ k : ℤ, q*k ≤ 2*R-P-μ ∨ 2*R-P+μ ≤ q*k)
    (g : Grid S q)
    (h : ∀ w ∈ S, (D-R < w.2 ∧ w.2 < P-R) ∨
      (D+R-P < w.2 ∧ w.2 < R)) :
    (P = q → S.card ≤ 2) ∧ S.card ≤ 4 ∧ (1 ≤ S.card → D < P) ∧
    (2 ≤ S.card → D < P-μ) ∧ (3 ≤ S.card → D < P-q) ∧
    (4 ≤ S.card → D < P-q-μ) := by
  let A := S.filter fun w => w.2 < 0
  let C := S.filter fun w => ¬ w.2 < 0
  have hadd : A.card + C.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun w : ℤ × ℤ => w.2 < 0)
  have hA : ∀ w ∈ A, D-R < w.2 ∧ w.2 < P-R := by
    intro w hw
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hw
    have := h w hm
    omega
  have hC : ∀ w ∈ C, D+R-P < w.2 ∧ w.2 < R := by
    intro w hw
    obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hw
    have := h w hm
    omega
  have ha : A ⊆ S := Finset.filter_subset _ _
  have hc : C ⊆ S := Finset.filter_subset _ _
  have hq' : 0 < q := by omega
  have lowA (n : ℕ) (hn : n < A.card) : ∃ a ∈ A, D-R < a.2 ∧ a.2 < P-R-n*q := by
    obtain ⟨a,ha,b,hb,he⟩ := (g.sub ha).span_of_lt hq' hn
    exact ⟨a,ha,(hA a ha).1,by have := hA b hb; omega⟩
  have lowC (n : ℕ) (hn : n < C.card) : ∃ c ∈ C, D+R-P < c.2 ∧ c.2 < R-n*q := by
    obtain ⟨a,ha,b,hb,he⟩ := (g.sub hc).span_of_lt hq' hn
    exact ⟨a,ha,(hC a ha).1,by have := hC b hb; omega⟩
  have both (n : ℕ) (hna : n < A.card) (hnc : n < C.card) : D < P-n*q-μ := by
    obtain ⟨a,h₁,hl,hu⟩ := lowA n hna
    obtain ⟨c,h₂,hl',hu'⟩ := lowC n hnc
    have ne : c ≠ a := by
      intro e
      have h₃ := (Finset.mem_filter.mp h₁).2
      have h₄ := (Finset.mem_filter.mp h₂).2
      exact h₄ (e.symm ▸ h₃)
    obtain ⟨k,_,hk⟩ := g c (hc h₂) a (ha h₁) ne
    have := sep k
    omega
  have wide (n : ℕ) (hn : n < A.card ∨ n < C.card) : D < P-n*q := by
    rcases hn with hn|hn
    · obtain ⟨a,_,h₁,h₂⟩ := lowA n hn
      omega
    · obtain ⟨a,_,h₁,h₂⟩ := lowC n hn
      omega
  have atMost : A.card ≤ 2 ∧ C.card ≤ 2 := by
    by_contra hn
    have hw := wide 2 (by omega)
    norm_num at hw
    omega
  have step (h : 1 < A.card ∨ 1 < C.card) : D < P-q := by simpa using wide 1 h
  refine ⟨?_,by omega,?_,?_,fun hn => step (by omega),?_⟩
  · intro he
    by_contra hn
    have := step (by omega)
    omega
  · intro hn
    simpa using wide 0 (by omega)
  · intro hn
    by_cases h2 : 1 < A.card ∨ 1 < C.card
    · have := step h2
      omega
    simpa using both 0 (by omega) (by omega)
  · intro hn
    simpa using both 1 (by omega) (by omega)

/-- Two upper ends. Their overlap has width P - |D - (2R-P)|. -/
theorem same_end {P R D q : ℤ} {S : Labels} (hp : 0 < P) (hq : P ≤ 2*q)
    (g : Grid S q) (h : ∀ w ∈ S, (R-P < w.2 ∧ w.2 < R) ∧ (R-P < D-w.2 ∧ D-w.2 < R)) :
    (P = q → S.card ≤ 1) ∧ S.card ≤ 2 ∧
    (1 ≤ S.card → 2*R-2*P < D ∧ D < 2*R) ∧
    (2 ≤ S.card → 4*R-3*P < 2*D ∧ 2*D < 4*R-P) := by
  have wide (n : ℕ) (hn : n < S.card) :
      (n:ℤ)*q < P ∧ 2*R-2*P+n*q < D ∧ D < 2*R-n*q := by
    obtain ⟨a,ha,b,hb,he⟩ := g.span_of_lt (by omega) hn
    have := h a ha
    have := h b hb
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    by_contra hn
    have := wide 1 (by omega)
    norm_num at this
    omega
  · by_contra hn
    have := wide 2 (by omega)
    norm_num at this
    omega
  · intro hn
    simpa using (wide 0 hn).2
  · intro hn
    have := wide 1 hn
    norm_num at this
    omega

/-- Signed targets can be reflected without changing cardinality or spacing. -/
theorem reflect_wins {i j : ℕ} {P G D q : ℤ} {S : Labels} (g : Grid S q)
    (h : ∀ w ∈ S, win P G i w.2 ∧ win P G j (D-w.2)) :
    ∃ C : Labels, C.card = S.card ∧ Grid C q ∧
      ∀ w ∈ C, win P G i w.2 ∧ win P G j (|D|-w.2) := by
  by_cases hD : 0 ≤ D
  · exact ⟨S,rfl,g,by simpa only [abs_of_nonneg hD] using h⟩
  let f := fun w : ℤ × ℤ => (w.1,-w.2)
  have inj : Function.Injective f := by
    intro a b he
    simpa [f,Prod.ext_iff] using he
  refine ⟨S.image f, Finset.card_image_of_injective _ inj,?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,he⟩ := g v hv u hu (by intro h; exact hab (congrArg f h.symm))
    exact ⟨k,hk,by dsimp only [f]; omega⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    have he : |D| - (f u).2 = -(D-u.2) := by
      dsimp only [f]; rw [abs_of_neg (by omega : D<0)]; omega
    rw [he]
    simpa only [f,win,abs_neg] using h u hu

end Ruzsa.Geo

