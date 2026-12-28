import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
An exact cover checker for two parameter rectangles. A triple (p,g,j)
means homogeneous integer coordinates. An interval endpoint (a,b,c)
means a*p + b*g + c*j. No rounding and no general-position assumption.
-/
namespace Ruzsa.Geo

structure Vec where
  p : ℤ
  g : ℤ
  j : ℤ
  deriving Repr, BEq, DecidableEq

def dot (l x : Vec) := l.p*x.p + l.g*x.g + l.j*x.j

def mix (a b : Vec) (m n : ℤ) : Vec :=
  ⟨m*a.p+n*b.p,m*a.g+n*b.g,m*a.j+n*b.j⟩

theorem dot_mix (l a b : Vec) (m n : ℤ) :
    dot l (mix a b m n) = m*dot l a+n*dot l b := by
  simp only [dot,mix]
  ring

structure Tri where
  a : Vec
  b : Vec
  c : Vec
  deriving Repr

def Inside (x : Vec) (t : Tri) : Prop :=
  ∃ r s u k : ℤ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ u ∧ 0 < k ∧
    ∀ l : Vec, k * dot l x = r * dot l t.a + s * dot l t.b + u * dot l t.c

def Tri.next (t : Tri) : Tri := ⟨t.b,t.c,t.a⟩

theorem Inside.next {x t} (h : Inside x t) : Inside x t.next := by
  obtain ⟨r,s,u,k,hr,hs,hu,hk,he⟩ := h
  refine ⟨s,u,r,k,hs,hu,hr,hk,fun l => ?_⟩
  rw [he]
  simp only [Tri.next]
  ring

def Tri.rotate (t : Tri) (i : ℕ) : Tri :=
  if i = 0 then t else if i = 1 then t.next else t.next.next

theorem Inside.rotate {x t} (h : Inside x t) (i : ℕ) : Inside x (t.rotate i) := by
  unfold Tri.rotate
  split
  · exact h
  split
  · exact h.next
  · exact h.next.next

theorem Inside.split {x t} (h : Inside x t) (m n : ℤ) (hm : 0 < m) (hn : 0 < n) :
    Inside x ⟨t.a,mix t.a t.b m n,t.c⟩ ∨ Inside x ⟨mix t.a t.b m n,t.b,t.c⟩ := by
  obtain ⟨r,s,u,k,hr,hs,hu,hk,he⟩ := h
  rcases le_total (s*m) (r*n) with h|h
  · left
    refine ⟨r*n-s*m,s,u*n,k*n,by omega,hs,mul_nonneg hu hn.le,mul_pos hk hn,fun l => ?_⟩
    dsimp only
    rw [dot_mix,mul_right_comm k n,he]
    ring
  · right
    refine ⟨r,s*m-r*n,u*m,k*m,hr,by omega,mul_nonneg hu hm.le,mul_pos hk hm,fun l => ?_⟩
    dsimp only
    rw [dot_mix,mul_right_comm k m,he]
    ring

def Domain (B : Bool) (x : Vec) : Prop :=
  0 < x.p ∧
  if B then 24*x.p ≤ 5*x.g ∧ x.g ≤ 5*x.p ∧ 11*x.p ≤ 10*x.j ∧ 2*x.j ≤ 3*x.p
  else 14*x.p ≤ 3*x.g ∧ 4*x.g ≤ 19*x.p ∧ x.p ≤ 2*x.j ∧ 2*x.j ≤ 3*x.p

def first : Bool → Tri
  | false => ⟨⟨12,56,6⟩,⟨12,57,6⟩,⟨12,57,18⟩⟩
  | true  => ⟨⟨10,48,11⟩,⟨10,50,11⟩,⟨10,50,15⟩⟩
def second : Bool → Tri
  | false => ⟨⟨12,56,6⟩,⟨12,56,18⟩,⟨12,57,18⟩⟩
  | true  => ⟨⟨10,48,11⟩,⟨10,48,15⟩,⟨10,50,15⟩⟩

theorem inside_rect {B x} (h : Domain B x) : Inside x (first B) ∨ Inside x (second B) := by
  cases B
  · simp [Domain] at h
    let u := 24*x.g-112*x.p
    let v := 2*x.j-x.p
    have hu : 0 ≤ u ∧ u ≤ 2*x.p := by unfold u; omega
    have hv : 0 ≤ v ∧ v ≤ 2*x.p := by unfold v; omega
    rcases le_total v u with h|h
    · left
      refine ⟨2*x.p-u,u-v,v,24,by omega,by omega,by omega,by decide,fun l => ?_⟩
      simp only [first,dot,u,v]
      ring
    · right
      refine ⟨2*x.p-v,v-u,u,24,by omega,by omega,by omega,by decide,fun l => ?_⟩
      simp only [second,dot,u,v]
      ring
  · simp [Domain] at h
    let u := 20*x.g-96*x.p
    let v := 10*x.j-11*x.p
    have hu : 0 ≤ u ∧ u ≤ 4*x.p := by unfold u; omega
    have hv : 0 ≤ v ∧ v ≤ 4*x.p := by unfold v; omega
    rcases le_total v u with h|h
    · left
      refine ⟨4*x.p-u,u-v,v,40,by omega,by omega,by omega,by decide,fun l => ?_⟩
      simp only [first,dot,u,v]
      ring
    · right
      refine ⟨4*x.p-v,v-u,u,40,by omega,by omega,by omega,by decide,fun l => ?_⟩
      simp only [second,dot,u,v]
      ring

/-- Positive integral combinations avoid division at every subdivision. -/
inductive Tree where
  | leaf
  | cut (i m n : ℕ) (left right : Tree)
  deriving Repr

def verify (test : Tri → Bool) (t : Tri) : Tree → Bool
  | .leaf => test t
  | .cut i m n l r =>
      let v := t.rotate i
      let w := mix v.a v.b (m+1) (n+1)
      verify test ⟨v.a,w,v.c⟩ l && verify test ⟨w,v.b,v.c⟩ r

theorem verify_sound {test : Tri → Bool} {P : Prop} {x : Vec}
    (ht : ∀ t, Inside x t → test t = true → P)
    (a : Tree) (t : Tri) (h : Inside x t) (hv : verify test t a = true) : P := by
  induction a generalizing t with
  | leaf => exact ht t h hv
  | cut i m n l r ihl ihr =>
    simp only [verify,Bool.and_eq_true] at hv
    rcases (h.rotate i).split (m+1) (n+1) (by omega) (by omega) with hl|hr
    · exact ihl _ hl hv.1
    · exact ihr _ hr hv.2

end Ruzsa.Geo

