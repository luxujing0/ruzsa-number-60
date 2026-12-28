import Geo.Score
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find

/-!
# Lattice lifts for the projected set

Everything is integral. `height` is 48p times the sum coordinate T of §3.
For coverage we advance by a single horizontal unit, wrapping by Q as needed.
For normalization the residue is first represented by a nonpositive integer
strictly greater than -m. This realizes the parallelogram reduction directly.
-/
namespace Ruzsa.Params

structure Geometry (p m d V J : ℤ) (B : Bool) : Prop where
  hp : 1324 ≤ p
  hm : 0 < m
  hd : 0 ≤ d
  hd' : d ≤ 16
  dom : Geo.Domain B ⟨48*p,24*(2*V+1),J⟩
  eqH : 12*((9*p-d)*(24*(2*V+1))-48*m) =
    if B then 42*(48*p)-4*(24*(2*V+1))+24*J else 6*(24*(2*V+1))-6*(48*p)+24*J

def height (X Y : ℤ) := 48*Y + 24*X - 2

def kdigit (p X : ℤ) : ℤ := if X < 13*p then 2 else 3

variable {p m d V J : ℤ} {B : Bool}

/-- Common linear inequalities for both rows of the parameter table. -/
theorem Geometry.bounds (h : Geometry p m d V J B) :
    let P := 48*p
    let G := 24*(2*V+1)
    let H := (9*p-d)*G-48*m
    0 < P ∧ 14*P ≤ 3*G ∧ G ≤ 5*P ∧ P ≤ 2*J ∧ 2*J ≤ 3*P ∧
      J ≤ H ∧ H < 5*P ∧ H-J < G := by
  have h₁ := h.dom
  have h₂ := h.eqH
  cases B <;> simp only [Geo.Domain,Bool.false_eq_true,ite_true,ite_false] at h₁ h₂ ⊢ <;> omega

/-- Any integer-valued strictly increasing walk with steps at most G
comes within distance G/2 of zero. -/
private theorem near_zero {G : ℤ} (f : ℤ → ℤ)
    (step : ∀ z, f z < f (z+1) ∧ f (z+1) ≤ f z + G) :
    ∃ z : ℤ, 2*|f z| ≤ G := by
  have walk (z : ℤ) (n : ℕ) : f z + n ≤ f (z+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := (step (z+n)).1
      rw [Nat.cast_succ,← add_assoc,← add_assoc]
      omega
  let x := -((f 0).toNat : ℤ)
  have hx : f x ≤ 0 := by
    have hh := walk x (f 0).toNat
    rw [show x + (f 0).toNat = 0 by unfold x; omega] at hh
    omega
  have hex : ∃ n : ℕ, 0 < f (x+n) := by
    refine ⟨(1-f x).toNat,?_⟩
    have hw := walk x (1-f x).toNat
    omega
  let n := Nat.find hex
  have hu : 0 < f (x+n) := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra hn
    have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, Nat.cast_zero,add_zero] at hu
    omega
  have hl : f (x+((n-1 : ℕ) : ℤ)) ≤ 0 :=
    le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
  have hm := (step (x+((n-1 : ℕ) : ℤ))).2
  rw [show x + ((n-1 : ℕ) : ℤ) + 1 = x+n by omega] at hm
  by_cases h : 2*f (x+n) ≤ G
  · exact ⟨x+n,by rw [abs_of_pos hu]; exact h⟩
  exact ⟨x+((n-1 : ℕ) : ℤ),by rw [abs_of_nonpos hl]; omega⟩

/-- The horizontal digit interval has length exactly Q.
A successor either stays in it or wraps from the last integer to the first. -/
private theorem wrap {s Q x y a b : ℤ} (hq : 0 < Q)
    (hx : s ≤ x ∧ x < s+Q) (hy : s ≤ y ∧ y < s+Q)
    (he : y = x+1+(b-a)*Q) :
    (b = a ∧ y = x+1) ∨ (b = a-1 ∧ x = s+Q-1 ∧ y = s) := by
  by_cases h : b = a
  · exact Or.inl ⟨h,by rw [he,h,sub_self,zero_mul,add_zero]⟩
  have hb : b = a-1 := by
    by_cases h₁ : a+1 ≤ b
    · linarith only [mul_le_mul_of_nonneg_right h₁ hq.le,hx.1,hy.2,he]
    by_cases h₂ : b ≤ a-2
    · linarith only [mul_le_mul_of_nonneg_right h₂ hq.le,hx.2,hy.1,he,
        show 1 ≤ Q by omega]
    omega
  have he' : y = x+1-Q := by rw [he,hb]; ring
  exact Or.inr ⟨hb,by omega,by omega⟩

set_option maxHeartbeats 800000 in
theorem Geometry.coverLift (h : Geometry p m d V J B) (t : ℤ) :
    ∃ X Y : ℤ, (Y-V*X)%m=t%m ∧ 9*p≤X ∧ X<18*p ∧
      2*|height X Y - kdigit p X * J| ≤ 24*(2*V+1) := by
  let Q := 9*p-d
  let G := 24*(2*V+1)
  let H := Q*G-48*m
  have hp := h.hp
  have hd := h.hd
  have hd' := h.hd'
  have hq : 0 < Q := by dsimp only [Q]; omega
  have hb : 0 < J ∧ J < G ∧ J ≤ H ∧ H-J < G := by
    have hh := h.bounds
    dsimp only [H,Q,G] at *
    omega
  let a := fun z : ℤ => -((z-9*p)/Q)
  let X := fun z : ℤ => z + a z*Q
  let Y := fun z : ℤ => V*X z+t-a z*m
  let f := fun z : ℤ => height (X z) (Y z) - kdigit p (X z)*J
  have hx (z : ℤ) : 9*p ≤ X z ∧ X z < 9*p+Q := by
    have e : X z = 9*p + (z-9*p)%Q := by
      dsimp only [X,a]
      linarith only [Int.emod_add_mul_ediv (z-9*p) Q]
    rw [e]
    have h₁ := Int.emod_nonneg (z-9*p) hq.ne'
    have h₂ := Int.emod_lt_of_pos (z-9*p) hq
    omega
  have step (z : ℤ) : f z < f (z+1) ∧ f (z+1) ≤ f z + G := by
    have e : X (z+1) = X z+1+(a (z+1)-a z)*Q := by dsimp only [X]; ring
    have he : f (z+1) = f z + G + (a (z+1)-a z)*H -
        (kdigit p (X (z+1)) - kdigit p (X z))*J := by
      dsimp only [f,Y,height,X,H,G]
      ring
    rcases wrap hq (hx z) (hx (z+1)) e with ⟨ha,hx'⟩|⟨ha,hx',hy'⟩
    · rw [he,ha,hx',sub_self,zero_mul,add_zero]
      unfold kdigit
      split_ifs <;> norm_num <;> omega
    · have hk : kdigit p (X z) = 3 := by
        rw [kdigit,ite_eq_right]
        dsimp only [Q] at hx'
        omega
      have hk' : kdigit p (X (z+1)) = 2 := by rw [kdigit,ite_eq_left]; omega
      rw [he,ha,hk,hk',show a z-1-a z = -1 by ring]
      norm_num
      omega
  obtain ⟨z,hz⟩ := near_zero f step
  refine ⟨X z,Y z,?_,(hx z).1,?_,hz⟩
  · rw [show Y z - V*X z = t + -(a z*m) by dsimp only [Y]; ring]
    exact Int.add_neg_mul_emod_self_right _ _ _
  · have hu := (hx z).2
    dsimp only [Q] at hu
    omega

private theorem nearest_digit {X : ℤ} (hp : 0 < p) (hx : 0 ≤ X) (hu : X ≤ 9*p) :
    ∃ e : ℤ, 0 ≤ e ∧ e ≤ 9 ∧ 2*|X-e*p| ≤ p := by
  let e := (2*X+p)/(2*p)
  let r := (2*X+p)%(2*p)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < 2*p := Int.emod_lt_of_pos _ (by omega)
  have he : r+2*p*e = 2*X+p := Int.emod_add_mul_ediv _ _
  have hlo : 2*e*p ≤ 2*X+p := by linarith only [he,hr]
  have hhi : 2*X-p < 2*e*p := by linarith only [he,hr']
  have he₀ : 0 ≤ e := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_right (show e ≤ -1 by omega) hp.le
    linarith only [h,hhi,hx,hp]
  have he₉ : e ≤ 9 := by
    by_contra hn
    have h := mul_le_mul_of_nonneg_right (show 10 ≤ e by omega) hp.le
    linarith only [h,hlo,hu,hp]
  refine ⟨e,he₀,he₉,?_⟩
  rcases le_total 0 (X-e*p) with h|h
  · rw [abs_of_nonneg h]; linarith only [hhi]
  rw [abs_of_nonpos h]; linarith only [hlo]

/-- Choose a nonpositive representative -r and set X = ceil((48r+2)/G).
This places the two reduced coordinates in the half-open fundamental domain. -/
private theorem normalization (h : Geometry p m d V J B) (t : ℤ) :
    let G := 24*(2*V+1)
    ∃ X Y : ℤ, (Y-V*X)%m=t%m ∧ 0 ≤ X ∧ X ≤ 9*p ∧
      0 ≤ height X Y ∧ height X Y < G ∧
      0 ≤ G*X-height X Y ∧ G*X-height X Y < 48*m := by
  let G := 24*(2*V+1)
  have hg : 0 < G := by have hb := h.bounds; unfold G; omega
  have hm := h.hm
  let r := (-t)%m
  let s := 48*r+2
  let X := -((-s)/G)
  let Y := V*X-r
  have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hr' : r < m := Int.emod_lt_of_pos _ hm
  have hs : 0 ≤ s ∧ s < 48*m := by unfold s; omega
  have he : height X Y = G*X-s := by
    unfold height Y s G
    ring
  have he' : height X Y = (-s)%G := by
    rw [he]
    unfold X
    linarith only [Int.emod_add_mul_ediv (-s) G]
  have ht : 0 ≤ height X Y := he' ▸ Int.emod_nonneg _ hg.ne'
  have ht' : height X Y < G := he' ▸ Int.emod_lt_of_pos _ hg
  have hx : 0 ≤ X := by
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg hg (lt_of_not_ge hn)
    omega
  have hx' : X ≤ 9*p := by
    by_contra hn
    have hd := h.hd
    have hv : 9*p-d+1 ≤ X := by omega
    have hh : 48*m ≤ (9*p-d)*G := by
      have hb := h.bounds
      unfold G
      omega
    linarith only [mul_le_mul_of_nonneg_right hv hg.le,hh,he,ht',hs.2]
  have hs' : G*X-height X Y = s := by rw [he]; ring
  have hlo : 0 ≤ G*X-height X Y := by rw [hs']; exact hs.1
  have hhi : G*X-height X Y < 48*m := by rw [hs']; exact hs.2
  refine ⟨X,Y,?_,hx,hx',ht,ht',hlo,hhi⟩
  have hy : Y-V*X = t + m*((-t)/m) := by
    unfold Y r
    linarith only [Int.emod_add_mul_ediv (-t) m]
  rw [hy]
  exact Int.add_mul_emod_self_left ..

/-- The two normalized inequalities bound the lattice indices even when
the contributing lift lies outside the chosen fundamental domain. -/
private theorem key_bounds {X X' T T' a z : ℤ} (h : Geometry p m d V J B)
    (ht : 0 ≤ T) (htu : T < 24*(2*V+1))
    (hs : 0 ≤ 24*(2*V+1)*X-T) (hsu : 24*(2*V+1)*X-T < 48*m)
    (hx' : 0 ≤ X') (hx'u : X' < 32*p)
    (ht' : -4*(48*p) < T') (ht'u : T' < 13*(48*p))
    (ex : X' = X+a*(9*p-d)+z)
    (et : T' = T+a*((9*p-d)*(24*(2*V+1))-48*m)+z*(24*(2*V+1))) :
    Geo.KeyOK (a,z) := by
  let P := 48*p
  let G := 24*(2*V+1)
  let M := 48*m
  let H := (9*p-d)*G-M
  let s := G*X-T
  change T < G at htu
  change 0 ≤ s at hs
  change s < M at hsu
  change -4*P < T' at ht'
  change T' < 13*P at ht'u
  change T' = T+a*H+z*G at et
  have hp := h.hp
  have hd := h.hd'
  have hb : 0 < P ∧ 14*P ≤ 3*G ∧ G ≤ 5*P ∧ P ≤ 2*J ∧ 2*J ≤ 3*P ∧
      J ≤ H ∧ H < 5*P ∧ H-J < G := h.bounds
  have hg : 0 < G := by omega
  have hh : 0 < H := by omega
  have hm : 0 < M := by omega
  have hm₀ : 8*p*G+P ≤ M := by
    have hq := mul_le_mul_of_nonneg_right (show 8*p+2 ≤ 9*p-d by omega) hg.le
    have hmax : (9*p-d)*G-M < 5*P := hb.2.2.2.2.2.2.1
    linarith only [hq,hmax,hb.1,hb.2.1]
  have hm₁ : 13*P ≤ M := by
    have hq := mul_le_mul_of_nonneg_right (show 3 ≤ 8*p by omega) hg.le
    linarith only [hq,hb.1,hb.2.1,hm₀]
  have eq : T' = G*X'-s-a*M := by
    rw [et,ex]
    unfold s H
    ring
  have ha : -1 ≤ a := by
    by_contra hn
    have hle := mul_le_mul_of_nonneg_right (show a ≤ -2 by omega) hm.le
    linarith only [hle, eq, mul_nonneg hg.le hx', hsu, hm₁, ht'u]
  have hau : a ≤ 3 := by
    by_contra hn
    have hge := mul_le_mul_of_nonneg_right (show 4 ≤ a by omega) hm.le
    linarith only [hge, eq, mul_lt_mul_of_pos_left hx'u hg, hs, hm₀, ht']
  have hz : -5 ≤ z := by
    by_contra hn
    have hle := mul_le_mul_of_nonneg_right (show z ≤ -6 by omega) hg.le
    linarith only [hle,mul_le_mul_of_nonneg_right hau hh.le,et,htu,ht',hb.2.1,
      hb.2.2.2.2.2.2.1,hb.1]
  have hzu : z ≤ 3 := by
    by_contra hn
    have hge := mul_le_mul_of_nonneg_right (show 4 ≤ z by omega) hg.le
    linarith only [hge,mul_le_mul_of_nonneg_right ha hh.le,et,ht,ht'u,hb.2.1,
      hb.2.2.2.2.2.2.1,hb.1]
  exact ⟨ha,hau,hz,hzu⟩

/-- A specified normalized lift suffices, so a single target can be
checked by evaluating its 45 costs without any subdivision certificate. -/
theorem Geometry.liftKeys (h : Geometry p m d V J B) {t X Y : ℤ}
    (hmod : (Y-V*X)%m=t%m) (ht : 0≤height X Y) (htu : height X Y < 24*(2*V+1))
    (hs : 0 ≤ 24*(2*V+1)*X-height X Y) (hsu : 24*(2*V+1)*X-height X Y < 48*m) :
    ∀ X' Y' : ℤ, (Y'-V*X')%m=t%m → 0≤X' → X'<32*p →
        -4*(48*p)<height X' Y' → height X' Y'<13*(48*p) →
        ∃ a z : ℤ, Geo.KeyOK (a,z) ∧ X'=X+a*(9*p-d)+z ∧
          Y'=Y+a*(V*(9*p-d)-m)+z*V := by
  intro X' Y' hmod' hx' hx'u ht' ht'u
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp
    (show Y'-V*X' ≡ Y-V*X [ZMOD m] from hmod'.trans hmod.symm)
  let z := X'-X-a*(9*p-d)
  have ex : X' = X+a*(9*p-d)+z := by unfold z; ring
  have ey : Y' = Y+a*(V*(9*p-d)-m)+z*V := by
    unfold z
    linarith only [ha]
  have et : height X' Y' = height X Y+a*((9*p-d)*(24*(2*V+1))-48*m)+z*(24*(2*V+1)) := by
    rw [ex,ey]
    unfold height
    ring
  exact ⟨a,z,key_bounds h ht htu hs hsu hx' hx'u ht' ht'u ex et,ex,ey⟩

theorem Geometry.normalLift (h : Geometry p m d V J B) (t : ℤ) :
    ∃ X Y e : ℤ, (Y-V*X)%m=t%m ∧ 0≤height X Y ∧ height X Y < 24*(2*V+1) ∧
      0≤e ∧ e≤9 ∧ 2*|X-e*p|≤p ∧
      ∀ X' Y' : ℤ, (Y'-V*X')%m=t%m → 0≤X' → X'<32*p →
        -4*(48*p)<height X' Y' → height X' Y'<13*(48*p) →
        ∃ a z : ℤ, Geo.KeyOK (a,z) ∧ X'=X+a*(9*p-d)+z ∧
          Y'=Y+a*(V*(9*p-d)-m)+z*V := by
  obtain ⟨X,Y,hmod,hx,hxu,ht,htu,hs,hsu⟩ := normalization h t
  obtain ⟨e,he,heu,hnear⟩ := nearest_digit (by have hp := h.hp; omega) hx hxu
  exact ⟨X,Y,e,hmod,ht,htu,he,heu,hnear,h.liftKeys hmod ht htu hs hsu⟩

end Ruzsa.Params

