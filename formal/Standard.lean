import Bridge.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-! The computational predicate Good gives the standard ordered-pair statement. -/
namespace Ruzsa

private theorem count_of_pairs (L : List (ℕ × ℕ)) (m t : ℕ) :
    (L.map (fun z => (z.1 + z.2) % m)).count t =
      (L.filter (fun z => decide ((z.1 + z.2) % m = t))).length := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih,List.filter_cons,decide_eq_true_eq]
    split <;> simp

/-- Ordered pairs include the diagonal. Passing to ZMod changes no multiplicities
because the witness in Good already consists of distinct representatives below m. -/
theorem Good.to_finset {m : ℕ} (hm : 0 < m) (h : Good m) :
    ∃ A : Finset (ZMod m), ∀ t : ZMod m,
      1 ≤ ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ∧
      ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card ≤ 60 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨L,hn,hlt,hr⟩ := h
  let A := (L.map (fun k : ℕ => (k : ZMod m))).toFinset
  have mem (x : ZMod m) : x ∈ A ↔ x.val ∈ L := by
    simp only [A,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      rwa [ZMod.val_natCast_of_lt (hlt a ha)]
    · intro hx
      exact ⟨x.val,hx,ZMod.natCast_zmod_val _⟩
  refine ⟨A,fun t => ?_⟩
  have eq : ((A ×ˢ A).filter (fun z => z.1 + z.2 = t)).card =
      (L.flatMap fun x => L.map fun y => (x+y)%m).count t.val := by
    have em : (L.flatMap fun x => L.map fun y => (x+y)%m) =
        (L.product L).map (fun z => (z.1 + z.2)%m) := by
      simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    have hn' : (L.product L).Nodup := hn.product hn
    rw [em, count_of_pairs, ← List.toFinset_card_of_nodup (hn'.filter _)]
    have prod_mem (a b : ℕ) : (a,b) ∈ L.product L ↔ a ∈ L ∧ b ∈ L := List.mem_product
    apply Finset.card_bij (fun z _ => (z.1.val,z.2.val))
    · intro z hz
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
      simp only [List.mem_toFinset,List.mem_filter,prod_mem,decide_eq_true_eq]
      exact ⟨⟨(mem _).mp hx,(mem _).mp hy⟩,by rw [← ZMod.val_add,hs]⟩
    · intro z _ w _ he
      exact Prod.ext (ZMod.val_injective m (congrArg Prod.fst he))
        (ZMod.val_injective m (congrArg Prod.snd he))
    · rintro ⟨a,b⟩ hab
      simp only [List.mem_toFinset,List.mem_filter,prod_mem,decide_eq_true_eq] at hab
      obtain ⟨⟨ha,hb⟩,hs⟩ := hab
      have ea := ZMod.val_natCast_of_lt (hlt a ha)
      have eb := ZMod.val_natCast_of_lt (hlt b hb)
      refine ⟨((a:ZMod m),(b:ZMod m)),?_,Prod.ext ea eb⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨(mem _).mpr (ea.symm ▸ ha), (mem _).mpr (eb.symm ▸ hb)⟩,?_⟩
      apply ZMod.val_injective m
      change ((a : ZMod m) + (b : ZMod m)).val = t.val
      rwa [ZMod.val_add,ea,eb]
  rw [eq]
  exact hr t.val t.val_lt

end Ruzsa


