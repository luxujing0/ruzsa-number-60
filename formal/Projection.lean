import Geo.Check
import Geo.Vertical
import Roots.OneLift
import Params.Cover
import Params.Combined
import Bridge.Labels

/-! Assembly of the large-modulus argument. All lifts are counted with
labels, so the resulting upper bound survives reduction and deduplication. -/
namespace Ruzsa
open Params Geo

private theorem cover_sum {α β : Type} (S : Finset α) (L : List β)
    (f : β → Finset α) (w : β → ℕ)
    (hc : ∀ v ∈ S, ∃ k ∈ L, v ∈ f k)
    (hb : ∀ k ∈ L, (f k).card ≤ w k) : S.card ≤ (L.map w).sum := by
  classical
  induction L generalizing S with
  | nil =>
    have h0 : S = ∅ := by
      ext a
      simp
      intro h
      obtain ⟨k,hk,_⟩ := hc a h
      exact List.not_mem_nil hk
    simp [h0]
  | cons a L ih =>
    let C := S.filter fun v => v ∈ f a
    let D := S.filter fun v => ¬ v ∈ f a
    have hcard : C.card + D.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun v => v ∈ f a)
    have hle : C.card ≤ w a := (Finset.card_le_card
      (show C ⊆ f a from fun _ h => (Finset.mem_filter.mp h).2)).trans (hb a (by simp))
    have hri : D.card ≤ (L.map w).sum := by
      apply ih D _ (fun k hk => hb k (List.mem_cons_of_mem _ hk))
      intro v hv
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hv
      obtain ⟨k,hk,hk'⟩ := hc v hm
      rcases List.mem_cons.mp hk with e|h
      · subst k; exact (hn hk').elim
      · exact ⟨k,h,hk'⟩
    rw [List.map_cons,List.sum_cons,← hcard]
    exact Nat.add_le_add hle hri

private theorem key_mem {h z : ℤ} (hk : KeyOK (h,z)) : (h,z) ∈ keys := by
  simp only [KeyOK] at hk
  exact List.mem_flatMap.mpr ⟨h,by simp; omega,List.mem_map.mpr ⟨z,by simp; omega,rfl⟩⟩

private theorem digit_decomp {p : ℕ} [Fact p.Prime] {s : ℤ}
    (hs : -(p:ℤ) < s ∧ s < p) :
    ((s : ZMod p).val:ℤ) = s + (p:ℤ)*(if s < 0 then 1 else 0) := by
  by_cases hl : s < 0
  · have he : (s : ZMod p) = ((s + (p:ℤ) : ℤ) : ZMod p) := by simp
    rw [ite_eq_left hl,he,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega),mul_one]
  · rw [ite_eq_right hl,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega),mul_zero,add_zero]

variable {p n : ℕ} [Fact p.Prime] {m d V J : ℤ} {B : Bool}

private theorem bound_one (geo : Geometry p m d V J B)
    (A : Coeffs p n) (b : ZMod p) (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p))
    (X Y : ℤ) (e : ℕ) (he : 2*|X-(e:ℤ)*p| ≤ p)
    (k : Key) (hk : KeyOK k) :
    (atLift A b V J (X+k.1*(9*p-d)+k.2)
      (Y+k.1*(V*(9*p-d)-m)+k.2*V)).card ≤
      liftBound B e ⟨48*p,24*(2*V+1),J⟩ (height X Y)
        ((9*(p:ℤ)-d)*(24*(2*V+1))-48*m) d (X-(e:ℤ)*p) k := by
  let s := X-(e:ℤ)*p-k.1*d+k.2
  let u := (e:ℤ)+9*k.1-(if s < 0 then 1 else 0)
  have hs : -(p:ℤ) < s ∧ s < p := by
    have hl := geo.hd
    have hu := geo.hd'
    unfold KeyOK at hk
    have ha := mul_le_mul_of_nonneg_right hk.1 hl
    have hc := mul_le_mul_of_nonneg_right hk.2.1 hl
    have hlp := geo.hp
    have hab : -(X-(e:ℤ)*p) ≤ |X-(e:ℤ)*p| := neg_le_abs _
    have hab' : X-(e:ℤ)*p ≤ |X-(e:ℤ)*p| := le_abs_self _
    unfold s
    omega
  have hX : X+k.1*(9*p-d)+k.2 = ((s : ZMod p).val:ℤ)+(p:ℤ)*u := by
    rw [digit_decomp hs]
    unfold u s
    ring
  have ht : height (X+k.1*(9*p-d)+k.2) (Y+k.1*(V*(9*p-d)-m)+k.2*V) =
      height X Y + k.1*((9*(p:ℤ)-d)*(24*(2*V+1))-48*m) + k.2*(24*(2*V+1)) := by
    unfold height
    ring
  have hv := vertical_bound geo.dom (by dsimp; omega) (by dsimp; omega)
  have hf := atLift_bound A b hp hb B V J _ (Y+k.1*(V*(9*p-d)-m)+k.2*V) s u hs hX hv
  rw [ht] at hf
  exact hf

/-- For one fixed target it suffices to check the score of its own lifts. -/
theorem projection_upper_at (geo : Geometry p m d V J B)
    (A : Coeffs p n) (b : ZMod p) (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p)) (t X Y : ℤ)
    (e : ℕ) (close : 2*|X-(e:ℤ)*p| ≤ p)
    (hl : ∀ X' Y' : ℤ, (Y'-V*X')%m=t%m → 0≤X' → X'<32*p →
        -4*(48*p)<height X' Y' → height X' Y'<13*(48*p) →
        ∃ a z : ℤ, KeyOK (a,z) ∧ X'=X+a*(9*p-d)+z ∧
          Y'=Y+a*(V*(9*p-d)-m)+z*V)
    (peak : (keys.map (liftBound B e ⟨48*p,24*(2*V+1),J⟩ (height X Y)
      ((9*(p:ℤ)-d)*(24*(2*V+1))-48*m) d (X-(e:ℤ)*p))).sum ≤ 60) :
    (((pts A b V J) ×ˢ (pts A b V J)).filter (fun ab =>
      (proj V ab.1 + proj V ab.2) % m = t%m)).card ≤ 60 := by
  let f (k : Key) := atLift A b V J (X+k.1*(9*p-d)+k.2) (Y+k.1*(V*(9*p-d)-m)+k.2*V)
  refine le_trans (cover_sum _ keys f _ ?_ ?_) peak
  · rintro ⟨u,v⟩ huv
    obtain ⟨hm,hproj⟩ := Finset.mem_filter.mp huv
    obtain ⟨hw,hv⟩ := Finset.mem_product.mp hm
    have hx := pts_x hw
    have hx' := pts_x hv
    have hsum := pts_height geo hw hv
    have hpj : (u.2.2+v.2.2 - V*(u.2.1+v.2.1)) % m = t%m := by
      rw [show u.2.2+v.2.2 - V*(u.2.1+v.2.1) = proj V u + proj V v by unfold proj; ring]
      exact hproj
    obtain ⟨a,z,hk,hx,hy⟩ := hl _ _ hpj (by dsimp at hx hx'; omega)
      (by dsimp at hx hx'; omega) hsum.1 hsum.2
    exact ⟨(a,z),key_mem hk,Finset.mem_filter.mpr ⟨hm,hx,hy⟩⟩
  · intro k hk
    exact bound_one geo A b hp hb X Y e close k (keys_ok k hk)

theorem projection_upper (verified : ∀ B, verifyTen B = true) (geo : Geometry p m d V J B)
    (A : Coeffs p n) (b : ZMod p) (hp : 264 * max 5 n + 4 ≤ p)
    (hb : 2 * (A.a 0 : ZMod p) * b = (((p+1)/4 : ℕ) : ZMod p)) (t : ℤ) :
    (((pts A b V J) ×ˢ (pts A b V J)).filter (fun ab =>
      (proj V ab.1 + proj V ab.2) % m = t%m)).card ≤ 60 := by
  obtain ⟨X,Y,e,_,ht,hu,he,he',hnear,hl⟩ := geo.normalLift t
  let x : Vec := ⟨48*p,24*(2*V+1),J⟩
  let H := (9*(p:ℤ)-d)*(24*(2*V+1))-48*m
  have hh : 12*H = hstep B x := by
    cases B <;> simpa [H,hstep,x] using geo.eqH
  have close : 2*|X-(e.toNat:ℤ)*p| ≤ p := by simpa [he] using hnear
  apply projection_upper_at geo A b hp hb t X Y e.toNat close hl
  exact geometry verified geo.dom ht hu hh e.toNat (by omega) d _ geo.hd geo.hd'

/-- From any instance of the numerical conditions to a genuine subset
with 1 to 60 ordered representations of every residue. -/
theorem good_of_geometry (verified : ∀ B, verifyTen B = true)
    {M : ℕ} (hm : 0 < M) (h : HasGeometry M) : Good M := by
  obtain ⟨p,hp,n,d,V,B,J,hn,hb,even,geo⟩ := h
  let _ : Fact p.Prime := hp
  obtain ⟨A⟩ := exists_coeffs hn (by omega)
  obtain ⟨b,hh⟩ := exists_translation A (by omega)
  exact good_of_labels hm (pts A b V J) (proj V)
    (coverage geo even A b) (projection_upper verified geo A b hb hh)

end Ruzsa

