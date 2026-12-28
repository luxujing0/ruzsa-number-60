import Geo.Intervals

/-! A finite certificate for a sum of nonnegative expressions, each of
which has four possible versions according to the horizontal carry. -/
namespace Ruzsa.Geo
inductive Expr where
  | block (xs : List Atom)
  | add (a b : Expr)
  | mx (a b : Expr)
  | mul (k : ℕ) (a : Expr)
  deriving Repr

def Expr.cost (f : Atom → Bool) : Expr → ℕ
  | .block xs => (xs.filter f).length
  | .add a b => a.cost f + b.cost f
  | .mx a b => max (a.cost f) (b.cost f)
  | .mul k a => k * a.cost f

def Expr.tags : Expr → List Atom
  | .block xs => xs
  | .add a b => a.tags ++ b.tags
  | .mx a b => a.tags ++ b.tags
  | .mul _ a => a.tags

theorem Expr.mono (e : Expr) (f g : Atom → Bool)
    (h : ∀ a ∈ e.tags, f a = true → g a = true) : e.cost f ≤ e.cost g := by
  induction e with
  | block xs =>
    simp only [cost,tags] at *
    induction xs with
    | nil => exact le_rfl
    | cons a xs ih =>
      simp only [List.forall_mem_cons] at h
      have hi := ih h.2
      cases hf : f a with
      | false =>
        cases hg : g a <;> simp [hf,hg] <;> omega
      | true => simpa [hf,h.1 hf] using hi
  | add a b ha hb =>
    simp only [tags,List.forall_mem_append] at h
    exact add_le_add (ha h.1) (hb h.2)
  | mx a b ha hb =>
    simp only [tags,List.forall_mem_append] at h
    exact max_le_max (ha h.1) (hb h.2)
  | mul k a ha => exact Nat.mul_le_mul_left _ (ha h)

theorem Expr.empty (e : Expr) (h : e.tags = []) (f : Atom → Bool) : e.cost f = 0 := by
  induction e with
  | block xs => simp only [tags] at h; simp [cost,h]
  | add a b ha hb =>
    simp only [tags,List.append_eq_nil_iff] at h
    simp [cost,ha h.1,hb h.2]
  | mx a b ha hb =>
    simp only [tags,List.append_eq_nil_iff] at h
    simp [cost,ha h.1,hb h.2]
  | mul k a ha => simp [cost,ha h]

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving Repr

def Four.pick {α} (v : Four α) (k : ℕ) : α :=
  match k with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | _ => v.d

def Four.apply {α β} (v : Four α) (f : α → β) : Four β :=
  ⟨f v.a,f v.b,f v.c,f v.d⟩

@[simp] theorem Four.pick_apply {α β} (v : Four α) (f : α → β) (k : ℕ) :
    (v.apply f).pick k = f (v.pick k) := by
  simp only [pick,apply]
  split <;> rfl

def Four.atoms (v : Four Expr) := v.a.tags ++ v.b.tags ++ v.c.tags ++ v.d.tags

theorem Four.mem_atoms (v : Four Expr) (k : ℕ) {a} (ha : a ∈ (v.pick k).tags) :
    a ∈ v.atoms := by
  simp only [atoms,List.mem_append]
  unfold pick at ha
  split at ha <;> tauto

abbrev Key := ℤ × ℤ
abbrev Row := Key × Four Expr

def mode (s : ℤ) : ℕ :=
  if 33 < s then 0 else if 0 ≤ s then 1 else if -33 ≤ s then 2 else 3

def index (d r : ℤ) (k : Key) := mode (r - k.1*d + k.2)

def mask (rows : List Row) (d r : ℤ) : List ℕ :=
  rows.map (fun v => index d r v.1)

def patterns (rows : List Row) : List (List ℕ) :=
  ((List.range 17).flatMap (fun d : ℕ => (List.range 201).map
    (fun r : ℕ => mask rows d ((r:ℤ)-100)))).dedup

def KeyOK (k : Key) : Prop := -1 ≤ k.1 ∧ k.1 ≤ 3 ∧ -5 ≤ k.2 ∧ k.2 ≤ 3

theorem mask_mem (rows : List Row) (hk : ∀ v ∈ rows, KeyOK v.1)
    (d r : ℤ) (hd : 0 ≤ d) (hu : d ≤ 16) :
    mask rows d r ∈ patterns rows := by
  let x := max (-100 : ℤ) (min 100 r)
  have hx : -100 ≤ x ∧ x ≤ 100 := by unfold x; omega
  simp only [patterns,List.mem_dedup,List.mem_flatMap,List.mem_range,List.mem_map]
  refine ⟨d.toNat,by omega,(x+100).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg hd,Int.toNat_of_nonneg (by omega : 0 ≤ x+100),add_sub_cancel_right]
  apply List.map_congr_left
  intro v hv
  have hb := hk v hv
  unfold KeyOK at hb
  have h1 : -16 ≤ v.1.1*d := by nlinarith
  have h2 : v.1.1*d ≤ 48 := by nlinarith
  unfold index mode x
  split_ifs <;> omega

def total : List (Four ℕ) → List ℕ → ℕ
  | u::us, k::ks => u.pick k + total us ks
  | _, _ => 0

def table (f : Atom → Bool) (rows : List Row) :=
  rows.map fun v => v.2.apply (Expr.cost f)

def score (f : Atom → Bool) (rows : List Row) (d r : ℤ) :=
  (rows.map fun v => (v.2.pick (index d r v.1)).cost f).sum

theorem total_eq (f : Atom → Bool) (rows : List Row) (d r : ℤ) :
    total (table f rows) (mask rows d r) = score f rows d r := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [table,mask,score,List.map_cons,total,Four.pick_apply,List.sum_cons] at *
    rw [ih]

theorem score_mono (rows : List Row) (f g : Atom → Bool) (d r : ℤ)
    (h : ∀ a ∈ rows.flatMap (fun v => v.2.atoms), f a = true → g a = true) :
    score f rows d r ≤ score g rows d r := by
  induction rows with
  | nil => exact le_rfl
  | cons a rows ih =>
    simp only [List.flatMap_cons,List.forall_mem_append] at h
    simp only [score,List.map_cons,List.sum_cons]
    exact add_le_add (Expr.mono _ f g (fun _ hu => h.1 _ (Four.mem_atoms _ _ hu))) (ih h.2)

def trim (rows : List Row) := rows.filter fun v => !v.2.atoms.isEmpty

theorem score_trim (rows : List Row) (f : Atom → Bool) (d r : ℤ) :
    score f (trim rows) d r = score f rows d r := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    by_cases he : a.2.atoms = []
    · have hempty : (a.2.pick (index d r a.1)).tags = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v h
        have := a.2.mem_atoms (index d r a.1) h
        simp [he] at this
      have ht : trim (a::rows) = trim rows := by simp [trim,he]
      rw [ht,ih]
      simp [score,Expr.empty _ hempty]
    · have ht : trim (a::rows) = a :: trim rows := by simp [trim,he]
      rw [ht]
      simp only [score,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]

def testTri (rows : List Row) (modes : List (List ℕ)) (t : Tri) : Bool :=
  let labels := rows.flatMap (fun v => v.2.atoms)
  (candidates t labels).all (fun w =>
    let vals := table (possible t w) rows
    modes.all (fun u => decide (total vals u ≤ 60)))

def check (B : Bool) (R : List Row) (tree : Tree × Tree) : Bool :=
  let rows := trim R
  let test := testTri rows (patterns rows)
  verify test (first B) tree.1 && verify test (second B) tree.2

theorem check_sound {B R tree} (cert : check B R tree = true)
    (hk : ∀ v ∈ R, KeyOK v.1) {x} (hx : Domain B x) {q : ℤ}
    (hq : 0 ≤ q) (hu : q < 12*x.g) (d r : ℤ) (hd : 0 ≤ d) (hb : d ≤ 16) :
    score (hit x q) R d r ≤ 60 := by
  rw [← score_trim]
  let rows := trim R
  have hm := mask_mem rows (fun v hv => hk v (List.mem_filter.mp hv).1) d r hd hb
  have hs : ∀ t, Inside x t → testTri rows (patterns rows) t = true →
      score (hit x q) rows d r ≤ 60 := by
    intro t ht hv
    obtain ⟨w,hw,hw'⟩ := dominates ht hq hu (rows.flatMap (fun v => v.2.atoms))
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hv w hw) _ hm
    apply le_trans (score_mono rows _ _ d r hw')
    rw [← total_eq]
    exact of_decide_eq_true hc
  simp only [check,Bool.and_eq_true] at cert
  rcases inside_rect hx with h|h
  · exact verify_sound hs _ _ h cert.1
  · exact verify_sound hs _ _ h cert.2

end Ruzsa.Geo

