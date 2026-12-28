import Bridge.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.ProdSigma

namespace Ruzsa

/-- Labels may collide under projection. Counting labelled ordered pairs
still gives a valid upper bound for the resulting set of residues. -/
theorem good_of_labels {α : Type} {m : ℕ} (hm : 0 < m) (S : Finset α) (f : α → ℤ)
    (pos : ∀ t : ℤ, ∃ w ∈ S, ∃ v ∈ S, (f w + f v) % (m:ℤ) = t%(m:ℤ))
    (upper : ∀ t : ℤ, ((S ×ˢ S).filter (fun ab =>
      (f ab.1 + f ab.2) % (m:ℤ) = t%(m:ℤ))).card ≤ 60) : Good m := by
  classical
  let r : α → ℕ := fun w => (f w % (m:ℤ)).toNat
  let score : α × α → ℕ := fun ab => (r ab.1 + r ab.2)%m
  let pairs := S.toList.product S.toList
  have cast (x : α) : (r x : ℤ) = f x % (m:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have score_cast (w v : α) : (score (w,v) : ℤ) = (f w + f v) % (m:ℤ) := by
    change (((r w + r v)%m : ℕ) : ℤ) = _
    rw [Int.natCast_emod, Int.natCast_add, cast, cast, ← Int.add_emod]
  have rows : Bridge.folded m (S.toList.map r) = pairs.map score := by
    simp only [Bridge.folded, pairs, List.product, score, List.flatMap_map, List.map_map,
      List.map_flatMap, Function.comp_def]
  apply Bridge.good_of_folded hm (S.toList.map r)
  intro t ht
  rw [rows]
  have rem : (t : ℤ) % (m:ℤ) = (t:ℤ) := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt ht]
  have same (w v : α) :
      score (w,v) = t ↔ (f w+f v) % (m:ℤ) = (t:ℤ) % (m:ℤ) := by
    rw [← Int.ofNat_inj, score_cast, rem]
  constructor
  · obtain ⟨w, hw, v, hv, heq⟩ := pos t
    apply List.count_pos_iff.mpr
    exact List.mem_map.mpr ⟨(w,v), List.mem_product.mpr
      ⟨Finset.mem_toList.mpr hw, Finset.mem_toList.mpr hv⟩, (same w v).mpr heq⟩
  · rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    have nd : pairs.Nodup := S.nodup_toList.product S.nodup_toList
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    refine Nat.le_trans (Finset.card_le_card ?_) (upper t)
    rintro ⟨w,v⟩ h
    obtain ⟨hp,hq⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    obtain ⟨hw,hv⟩ := List.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_toList.mp hw, Finset.mem_toList.mp hv⟩, (same w v).mp (eq_of_beq hq)⟩

end Ruzsa
