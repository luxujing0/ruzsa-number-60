import Comparison
import Ruzsa60
import Dusart
import Example

/-! The uniform statements expressed using the minimum over all bases. -/
namespace Ruzsa

theorem Example.counts (t : ZMod 119746461) :
    1 ≤ ((Example.basis ×ˢ Example.basis).filter fun z => z.1 + z.2 = t).card ∧
    ((Example.basis ×ˢ Example.basis).filter fun z => z.1 + z.2 = t).card ≤ 60 :=
  Example.counts_of_domains Geo.domains t

theorem uniform_60_of_dusart (h : Dusart68) (m : ℕ) (hm : 0 < m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 :=
  uniform_60_of_checks_and_dusart checks h m hm

theorem number_le_60_of_gap (gap : Params.PrimeGap) (m : ℕ) (hm : 0 < m) :
    number m ≤ 60 :=
  number_le_of_feasible (uniform_60_set_of_gap gap m hm)

theorem adjacent_45_of_gap (gap : Params.PrimeGap) (m : ℕ) (hm : 0 < m) :
    |(number (m+1) : ℤ) - number m| ≤ 45 :=
  adjacent_of_uniform (uniform_60_set_of_gap gap) m hm

end Ruzsa
