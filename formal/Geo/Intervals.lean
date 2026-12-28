import Geo.Triangle
import Mathlib.Data.List.Dedup

/-!
A strict interval stays active at a target iff its lower endpoint is strictly
below and its upper endpoint is strictly above that target. Pick a largest
active lower endpoint, adjoining 0. Ties are broken by the sum of the three
vertex evaluations. This handles faces and vertices without continuity.
-/
namespace Ruzsa.Geo
def origin : Vec := ⟨0,0,0⟩
def roof : Vec := ⟨0,12,0⟩

structure Atom where
  lo : Vec
  hi : Vec
  deriving Repr, BEq, DecidableEq

def hit (x : Vec) (q : ℤ) (a : Atom) : Bool :=
  decide (dot a.lo x < q ∧ q < dot a.hi x)

def smaller (t : Tri) (u v : Vec) : Bool :=
  decide (dot u t.a < dot v t.a ∨ dot u t.b < dot v t.b ∨ dot u t.c < dot v t.c)

def weak (t : Tri) (u v : Vec) : Bool :=
  smaller t u v || !smaller t v u

def mass (t : Tri) (l : Vec) : ℤ := dot l t.a + dot l t.b + dot l t.c

def Before (x : Vec) (t : Tri) (u v : Vec) : Prop :=
  dot u x < dot v x ∨ (dot u x = dot v x ∧ mass t u ≤ mass t v)

theorem smaller_of_lt {t x u v} (hx : Inside x t) (h : dot u x < dot v x) :
    smaller t u v = true := by
  simp only [smaller,decide_eq_true_eq]
  by_contra hn
  have ha : dot v t.a ≤ dot u t.a := by omega
  have hb : dot v t.b ≤ dot u t.b := by omega
  have hc : dot v t.c ≤ dot u t.c := by omega
  obtain ⟨r,s,k,d,hr,hs,hk,hd,hf⟩ := hx
  have hh := mul_lt_mul_of_pos_left h hd
  rw [hf,hf] at hh
  exact (not_le_of_gt hh) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hr)
    (mul_le_mul_of_nonneg_left hb hs)) (mul_le_mul_of_nonneg_left hc hk))

theorem weak_of_before {t x u v} (hx : Inside x t) (h : Before x t u v) :
    weak t u v = true := by
  rcases h with h|⟨-,h⟩
  · simp [weak,smaller_of_lt hx h]
  · unfold mass at h
    simp [weak,smaller]
    omega

private theorem largest (x : Vec) (t : Tri) (u : Vec) (l : List Vec) :
    ∃ v ∈ u :: l, ∀ w ∈ u :: l, Before x t w v := by
  induction l generalizing u with
  | nil => exact ⟨u,by simp,by simp [Before]⟩
  | cons a l ih =>
    obtain ⟨v,hv,hall⟩ := ih a
    by_cases h : Before x t u v
    · exact ⟨v,List.mem_cons_of_mem _ hv,by simpa only [List.forall_mem_cons] using And.intro h hall⟩
    · refine ⟨u,by simp,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with hw|hw
      · subst w; simp [Before]
      have hw' := hall w hw
      unfold Before at *
      omega

def relevant (t : Tri) (a : Atom) : Bool :=
  smaller t a.lo roof && smaller t origin a.hi

def possible (t : Tri) (v : Vec) (a : Atom) : Bool :=
  relevant t a && weak t a.lo v && smaller t v a.hi

def candidates (t : Tri) (L : List Atom) : List Vec :=
  (origin :: ((L.filter (relevant t)).map Atom.lo)).dedup.filter (weak t origin)

theorem dominates {t x q} (hx : Inside x t) (hq : 0 ≤ q) (hu : q < 12*x.g)
    (L : List Atom) :
    ∃ v ∈ candidates t L, ∀ a ∈ L, hit x q a = true → possible t v a = true := by
  have ho : dot origin x = 0 := by simp [dot,origin]
  have ht : dot roof x = 12*x.g := by simp [dot,roof]
  have rel : ∀ a, hit x q a = true → relevant t a = true := by
    intro a h
    simp only [hit,decide_eq_true_eq] at h
    simp only [relevant,Bool.and_eq_true]
    exact ⟨smaller_of_lt hx (show dot a.lo x < dot roof x by omega),
      smaller_of_lt hx (show dot origin x < dot a.hi x by omega)⟩
  obtain ⟨v,hv,hall⟩ := largest x t origin ((L.filter (hit x q)).map Atom.lo)
  have hvq : dot v x ≤ q ∧ v ∈ origin :: ((L.filter (relevant t)).map Atom.lo) := by
    rcases List.mem_cons.mp hv with h|h
    · subst v; exact ⟨by omega,by simp⟩
    obtain ⟨a,hm,he⟩ := List.mem_map.mp h
    obtain ⟨hm,ha⟩ := List.mem_filter.mp hm
    have hv' := rel a ha
    simp only [hit,decide_eq_true_eq] at ha
    subst v
    exact ⟨ha.1.le,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hm,hv'⟩,rfl⟩)⟩
  refine ⟨v,List.mem_filter.mpr ⟨?_,weak_of_before hx (hall origin (by simp))⟩,?_⟩
  · simpa only [List.mem_dedup] using hvq.2
  · intro a hm ha
    have hw := weak_of_before hx (hall a.lo (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hm,ha⟩,rfl⟩)))
    have hv' := rel a ha
    simp only [hit,decide_eq_true_eq] at ha
    simp only [possible,Bool.and_eq_true]
    exact ⟨⟨hv',hw⟩,smaller_of_lt hx (lt_of_le_of_lt hvq.1 ha.2)⟩
end Ruzsa.Geo

