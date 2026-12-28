import Params.Points
import Bridge.WindowCover

/-!
# Coverage of all residues by the labelled point set

The two complementary root sums yield the required horizontal residues.
The digit table handles both possible carries. The vertical congruences are
then solved inside the open windows. Finally both points are projected.
-/
namespace Ruzsa.Params

variable {p n : ℕ} [Fact p.Prime] {m d V J : ℤ} {B : Bool}

private def shared (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

private theorem root_of_pos {A : Coeffs p n} {b c y : ZMod p} {i j : Fin 4}
    (h : 0 < counts A b c y i j) :
    ∃ u v : ZMod p, u + v = c ∧ curve A b i u + curve A b j v = y := by
  unfold counts at h
  obtain ⟨u,hu⟩ := Finset.card_pos.mp h
  exact ⟨u,c-u,add_sub_cancel _ _,by
    simpa only [Set.mem_toFinset,Set.mem_ofPred_eq,curve] using hu⟩

private theorem shared_root (hp : p ≠ 2) (A : Coeffs p n) (b : ZMod p) (X Y : ℤ) :
    ∃ i j : Fin 4, shared i.val j.val ∧ (i.val:ℤ)+j.val = kdigit p X ∧
      ∃ u v : ZMod p, u + v = (X : ZMod p) ∧ curve A b i u + curve A b j v = (Y : ZMod p) := by
  obtain ⟨h₂,h₃⟩ := complementary_counts hp A b X Y
  unfold kdigit
  split
  · by_cases h : 0 < counts A b X Y 0 2
    · exact ⟨0,2,by unfold shared; decide,by decide,root_of_pos h⟩
    exact ⟨1,1,by unfold shared; decide,by decide,root_of_pos (by omega)⟩
  · by_cases h : 0 < counts A b X Y 0 3
    · exact ⟨0,3,by unfold shared; decide,by decide,root_of_pos h⟩
    exact ⟨1,2,by unfold shared; decide,by decide,root_of_pos (by omega)⟩

private theorem digit_choices {i j : ℕ} {e : ℤ} (hij : shared i j)
    (he : ((i:ℤ)+j = 2 ∧ 8 ≤ e ∧ e ≤ 12) ∨ ((i:ℤ)+j = 3 ∧ 12 ≤ e ∧ e ≤ 17)) :
    ∃ a ∈ Geo.digits i, ∃ b ∈ Geo.digits j, a+b=e := by
  rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Geo.digits] at he ⊢ <;> omega

private theorem horizontal {i j : ℕ} {X : ℤ} {u v : ZMod p}
    (hij : shared i j) (hk : (i:ℤ)+j = kdigit p X)
    (hl : 9*(p:ℤ) ≤ X) (hu : X < 18*(p:ℤ)) (hs : u+v = (X : ZMod p)) :
    ∃ a ∈ Geo.digits i, ∃ b ∈ Geo.digits j,
      ((u.val:ℤ)+p*a)+((v.val:ℤ)+p*b) = X := by
  let c := (u.val:ℤ) + v.val
  have hc : (c : ZMod p) = (X : ZMod p) := by
    simpa only [c,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using hs
  obtain ⟨e,he⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c X p).mp hc
  have hc₀ : 0 ≤ c := by dsimp only [c]; omega
  have hc₁ : c < 2*(p:ℤ) := by
    have h₁ := ZMod.val_lt u
    have h₂ := ZMod.val_lt v
    dsimp only [c]
    omega
  have hp : 0 ≤ (p:ℤ) := by omega
  have hbounds : ((i:ℤ)+j = 2 ∧ 8 ≤ e ∧ e ≤ 12) ∨
      ((i:ℤ)+j = 3 ∧ 12 ≤ e ∧ e ≤ 17) := by
    unfold kdigit at hk
    split at hk
    next h =>
      refine Or.inl ⟨hk,?_,?_⟩
      · by_contra hn
        have hle := mul_le_mul_of_nonneg_left (show e ≤ 7 by omega) hp
        omega
      · by_contra hn
        have hge := mul_le_mul_of_nonneg_left (show 13 ≤ e by omega) hp
        omega
    next h =>
      refine Or.inr ⟨hk,?_,?_⟩
      · by_contra hn
        have hle := mul_le_mul_of_nonneg_left (show e ≤ 11 by omega) hp
        omega
      · by_contra hn
        have hge := mul_le_mul_of_nonneg_left (show 18 ≤ e by omega) hp
        omega
  obtain ⟨a,ha,b,hb,hab⟩ := digit_choices hij hbounds
  refine ⟨a,ha,b,hb,?_⟩
  rw [← hab, mul_add] at he
  dsimp only [c] at he
  omega

private theorem vertical (geo : Geometry p m d V J B) (even : J%2=0)
    {i j : ℕ} {X Y x x' : ℤ} (u v : ZMod p)
    (hij : shared i j) (hk : (i:ℤ)+j = kdigit p X) (hx : x+x'=X)
    (hy : u+v = (Y : ZMod p))
    (ht : 2*|height X Y - kdigit p X * J| ≤ 24*(2*V+1)) :
    ∃ y y' : ℤ, y+y'=Y ∧ (y : ZMod p) = u ∧ (y' : ZMod p) = v ∧
      Geo.win (48*(p:ℤ)) (24*(2*V+1)) i (48*y+24*x-1-(i:ℤ)*J) ∧
      Geo.win (48*(p:ℤ)) (24*(2*V+1)) j (48*y'+24*x'-1-(j:ℤ)*J) := by
  let D := height X Y - kdigit p X * J
  let a := 48*(u.val:ℤ)+24*x-1-(i:ℤ)*J
  have parity (r : ℤ) : (r*J)%2=0 := by rw [Int.mul_emod,even]; simp
  have hD : D%2=0 := by
    have h := parity (kdigit p X)
    unfold D height
    omega
  have ha : a%2=1 := by have h := parity i; unfold a; omega
  obtain ⟨k,hw,hw'⟩ := Geo.cover_window geo.dom
    (by dsimp only; omega) (by dsimp only; omega) i j hij D a ht hD ha
  let y := (u.val:ℤ) + (p:ℤ)*k
  have he : (y : ZMod p) = u := by simp [y]
  refine ⟨y,Y-y,by omega,he,?_,?_,?_⟩
  · rw [Int.cast_sub,he,← hy,add_sub_cancel_left]
  · rw [show 48*y+24*x-1-(i:ℤ)*J = a+48*(p:ℤ)*k by dsimp only [a,y]; ring]
    exact hw
  · have ht' : 48*(Y-y)+24*x'-1-(j:ℤ)*J = D-(a+48*(p:ℤ)*k) := by
      dsimp only [D,height,a,y]
      rw [← hk]
      linarith only [hx]
    rw [ht']
    exact hw'

theorem coverage (geo : Geometry p m d V J B) (even : J%2=0)
    (A : Coeffs p n) (b : ZMod p) (t : ℤ) :
    ∃ w ∈ pts A b V J, ∃ v ∈ pts A b V J, (proj V w + proj V v)%m=t%m := by
  obtain ⟨X,Y,hmod,hl,hu,ht⟩ := geo.coverLift t
  have hp : p ≠ 2 := by have h := geo.hp; omega
  obtain ⟨i,j,hij,hk,u,v,hs,hc⟩ := shared_root hp A b X Y
  obtain ⟨a,ha,a',ha',hx⟩ := horizontal hij hk hl hu hs
  let x := (u.val:ℤ)+(p:ℤ)*a
  let x' := (v.val:ℤ)+(p:ℤ)*a'
  have h₁ : (x : ZMod p) = u := by simp [x]
  have h₂ : (x' : ZMod p) = v := by simp [x']
  change x+x'=X at hx
  obtain ⟨y,y',hy,hy₁,hy₂,hw,hw'⟩ :=
    vertical geo even (curve A b i u) (curve A b j v) hij hk hx hc ht
  refine ⟨(i,x,y),(mem_pts geo).mpr ?_,(j,x',y'),(mem_pts geo).mpr ?_,?_⟩
  · refine ⟨a,ha,?_,?_,hw⟩
    · dsimp only; rw [h₁]
    · dsimp only; rw [h₁]; exact hy₁
  · refine ⟨a',ha',?_,?_,hw'⟩
    · dsimp only; rw [h₂]
    · dsimp only; rw [h₂]; exact hy₂
  · dsimp only [proj]
    rw [show y-V*x+(y'-V*x') = Y-V*X by rw [← hx,← hy]; ring]
    exact hmod

end Ruzsa.Params

