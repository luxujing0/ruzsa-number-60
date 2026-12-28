import Geo.TwoEnds
import Bridge.Full

namespace Ruzsa.Geo
/-- Complete Section 5. The count is for an arbitrary finite subset of
admissible labels, so no surjectivity of the local encodings is required. -/
theorem vertical_bound {B x} (hx : Domain B x) (hp : x.p%8=0) (hg : x.g%8=0) :
    VerticalBound B x.p x.g := by
  intro i j hij hj D t a S h
  by_cases hlow : j < 2
  · exact full_bound hx hp hg i j hij hlow D t a S h
  have hs := choices_shape hij hj t
  have hd : ∀ w ∈ S, w.1 ∈ choices i j t := fun w hw => (h w hw).1
  have phase : Phases S x.p a := fun w hw => (h w hw).2.1
  have wins : ∀ w ∈ S, win x.p x.g i w.2 ∧ win x.p x.g j (D-w.2) :=
    fun w hw => (h w hw).2.2
  unfold mult
  generalize choices i j t = ds at hs hd ⊢
  match ds with
  | [] =>
    have hz : S = ∅ := by
      ext u
      simp
      intro hu
      exact List.not_mem_nil (hd u hu)
    simp [hz]
  | [u] =>
    have g := phase.one (e:=u) (by simpa using hd)
    by_cases hi : i < 2
    · exact mixed hx hp hg hi (by omega) S g wins
    · exact two_ends hx hp hg (by omega) (by omega) (n:=1) (Or.inl rfl) S g wins
  | [v,w] =>
    have he : 2 ≤ i ∧ v%2 ≠ w%2 := by simpa [shape,hlow] using hs
    have g := phase.two (by omega) he.2 (by simpa using hd)
    exact two_ends hx hp hg he.1 (by omega) (n:=2) (Or.inr rfl) S g wins
  | [_,_,_] => simp [shape,hlow] at hs
  | _::_::_::_::_ => simp [shape] at hs

end Ruzsa.Geo

