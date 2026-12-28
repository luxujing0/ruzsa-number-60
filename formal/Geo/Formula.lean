import Geo.Score
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! All coordinates P,G,J,H,T used here are 48p times their values in
the manuscript (P = 48p). The atom test uses 12T to clear denominators. -/
namespace Ruzsa.Geo

def digits : ℕ → List ℤ
  | 0 => [0,1,2]
  | 1 => [4,5,6]
  | 2 => [8,11]
  | 3 => [12,15]
  | _ => []

def choices (i j : ℕ) (t : ℤ) : List ℤ :=
  (digits i).filter (fun e => decide (t-e ∈ digits j))

def mult (i j : ℕ) (t : ℤ) := (choices i j t).length

/-- Interval in 4 times the displacement from the pair centre. -/
structure Code where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Repr, BEq, DecidableEq

def box (a b : ℤ) : Code := ⟨-a,-b,a,b⟩

def full (k : ℤ) (n : ℕ) (l : ℤ) : List Code :=
  let a := 12-4*k-4*l
  [box a k] ++ (if n = 3 then [box a k] else []) ++
    (if 2 ≤ n ∧ l < 3 then [box (a-2) k] else [])

def wings (r : ℤ) : List Code :=
  [⟨4+2*r,-4,12-2*r,-4⟩,⟨-12+2*r,4,-4-2*r,4⟩]

def specs (B : Bool) (i j n : ℕ) : List Code :=
  if n = 0 then [] else
  if j < 2 then
    ((if i = 1 then [0,1,2,3] else [0,1,2] : List ℤ)).flatMap (full (↑i+↑j) n)
  else if i < 2 then [box (4-4*(i:ℤ)) (2+i), box (12-4*(i:ℤ)) ((i:ℤ)-2)]
  else if n = 1 then [box 4 0,box (-16) 4] ++ wings 0
  else (if B then [box 4 0,box (-16) 4,box 2 0,box (-18) 4]
    else [box 4 0,box 22 (-4),box 2 0,box 20 (-4)]) ++ wings 0 ++ wings 1

def Code.matches (P G D : ℤ) (w : Code) : Bool :=
  decide (w.a*P+w.b*G < 4*D ∧ 4*D < w.c*P+w.d*G)

def vertical (B : Bool) (P G : ℤ) (i j n : ℕ) (D : ℤ) : ℕ :=
  ((specs B i j n).filter (Code.matches P G D)).length

def hstep (B : Bool) (x : Vec) : ℤ :=
  if B then 42*x.p - 4*x.g + 24*x.j else 6*x.g - 6*x.p + 24*x.j

def center (B : Bool) (h z k : ℤ) : Vec :=
  if B then ⟨-42*h,4*h-12*z,12*k-24*h⟩
  else ⟨6*h,-6*h-12*z,12*k-24*h⟩

def atom (C : Vec) (w : Code) : Atom :=
  ⟨⟨C.p+3*w.a,C.g+3*w.b,C.j⟩,⟨C.p+3*w.c,C.g+3*w.d,C.j⟩⟩

def keep (B : Bool) (a : Atom) : Bool := relevant (first B) a || relevant (second B) a

def block (B : Bool) (h z : ℤ) (i j n : ℕ) : Expr :=
  .block (((specs B i j n).map (atom (center B h z (↑i+↑j)))).filter (keep B))

theorem hit_atom {B x H} (hh : 12*H = hstep B x) (T h z k : ℤ) (w : Code) :
    hit x (12*T) (atom (center B h z k) w) =
      w.matches x.p x.g (T+h*H+z*x.g-k*x.j) := by
  have hc : dot (center B h z k) x = 12*k*x.j-12*h*H-12*z*x.g := by
    cases B <;> simp [center,dot,hstep] at hh ⊢ <;> linear_combination h * hh
  have hlo : dot (atom (center B h z k) w).lo x =
      dot (center B h z k) x + 3*(w.a*x.p+w.b*x.g) := by
    simp only [atom,dot]
    ring
  have hhi : dot (atom (center B h z k) w).hi x =
      dot (center B h z k) x + 3*(w.c*x.p+w.d*x.g) := by
    simp only [atom,dot]
    ring
  simp only [hit,Code.matches,hlo,hhi,hc,decide_eq_decide]
  constructor <;> intro hf <;> constructor <;> linarith only [hf.1,hf.2]

theorem hit_keep {B x T} (hx : Domain B x) (ht : 0 ≤ T) (ht' : T < x.g)
    (a : Atom) (ha : hit x (12*T) a = true) : keep B a = true := by
  have rel : ∀ t, Inside x t → relevant t a = true := by
    intro t h
    have ho : dot origin x = 0 := by simp [dot,origin]
    have hr : dot roof x = 12*x.g := by simp [dot,roof]
    simp only [hit,decide_eq_true_eq] at ha
    simp only [relevant,Bool.and_eq_true]
    exact ⟨smaller_of_lt h (by omega),smaller_of_lt h (by omega)⟩
  rcases inside_rect hx with h|h <;> simp [keep,rel _ h]

theorem cost_block {B x T H} (hx : Domain B x) (ht : 0 ≤ T) (ht' : T < x.g)
    (hh : 12*H = hstep B x) (h z : ℤ) (i j n : ℕ) :
    (block B h z i j n).cost (hit x (12*T)) =
      vertical B x.p x.g i j n (T+h*H+z*x.g-((i:ℤ)+j)*x.j) := by
  simp only [block,Expr.cost,vertical]
  induction specs B i j n with
  | nil => rfl
  | cons w ws ih =>
    have eq := hit_atom hh T h z ((i:ℤ)+j) w
    cases hb : hit x (12*T) (atom (center B h z ((i:ℤ)+j)) w)
    · rw [hb] at eq
      cases hk : keep B (atom (center B h z ((i:ℤ)+j)) w) <;> simp only
        [List.map_cons,List.filter_cons,hk,hb,← eq,Bool.false_eq_true,ite_false,ite_true,ih]
    · have hk := hit_keep hx ht ht' _ hb
      rw [hb] at eq
      simp only [List.map_cons,List.filter_cons,hk,hb,← eq,ite_true,List.length_cons,ih]

def agg (v : ℕ → ℕ → ℕ) : ℕ :=
  v 0 0 + v 0 1 + v 1 3 + v 2 2 + v 2 3 + v 3 3 +
    max (v 0 2) (v 1 1) + max (v 0 3) (v 1 2)

def aggregate (v : ℕ → ℕ → Expr) : Expr :=
  .add (.add (.add (.add (.add (.add (.add (v 0 0) (v 0 1)) (v 1 3)) (v 2 2))
    (v 2 3)) (v 3 3)) (.mx (v 0 2) (v 1 1))) (.mx (v 0 3) (v 1 2))

def multiplier (i j : ℕ) := if i = j then 1 else 2

def weigh (i j a b k : ℕ) : ℕ :=
  multiplier i j * (max a b + if i = j then max a b else
    if k = 1 then b else if k = 2 then a else max a b)

def weight (i j : ℕ) (a b : Expr) (k : ℕ) : Expr :=
  .mul (multiplier i j) (.add (.mx a b) (if i = j then .mx a b else
    if k = 1 then b else if k = 2 then a else .mx a b))

def pair (B : Bool) (h z u : ℤ) (k i j : ℕ) : Expr :=
  weight i j (block B h z i j (mult i j u)) (block B h z i j (mult i j (u-1))) k

def scoreAt (B : Bool) (P G J U u : ℤ) (k i j : ℕ) : ℕ :=
  let D := U-((i:ℤ)+j)*J
  weigh i j (vertical B P G i j (mult i j u) D)
    (vertical B P G i j (mult i j (u-1)) D) k

def build (B : Bool) (e : ℕ) (k : Key) : Row :=
  let t := (e:ℤ)+9*k.1
  let F := fun u m => aggregate (pair B k.1 k.2 u m)
  (k, ⟨F t 0, F t 1, F (t-1) 2, F (t-1) 3⟩)

def keys : List Key :=
  ([-1,0,1,2,3] : List ℤ).flatMap fun h =>
    ([-5,-4,-3,-2,-1,0,1,2,3] : List ℤ).map fun z => (h,z)

def rowsFor (B : Bool) (e : ℕ) := keys.map (build B e)

theorem keys_ok : ∀ v ∈ keys, KeyOK v := by
  simp [keys,KeyOK]

theorem rows_ok (B : Bool) (e : ℕ) : ∀ v ∈ rowsFor B e, KeyOK v.1 := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨k,hk,rfl⟩
  exact keys_ok k hk

theorem weight_cost (i j : ℕ) (a b : Expr) (k : ℕ) (f : Atom → Bool) :
    (weight i j a b k).cost f = weigh i j (a.cost f) (b.cost f) k := by
  unfold weight weigh
  split_ifs <;> rfl

theorem agg_cost (v : ℕ → ℕ → Expr) (f : Atom → Bool) :
    (aggregate v).cost f = agg (fun i j => (v i j).cost f) := by rfl

def liftBound (B : Bool) (e : ℕ) (x : Vec) (T H d r : ℤ) (k : Key) :=
  let s := r-k.1*d+k.2
  let u := (e:ℤ)+9*k.1-(if s < 0 then 1 else 0)
  agg (scoreAt B x.p x.g x.j (T+k.1*H+k.2*x.g) u (mode s))

theorem built_cost {B x T H} (hx : Domain B x) (ht : 0 ≤ T) (ht' : T < x.g)
    (hh : 12*H = hstep B x) (d r : ℤ) (e : ℕ) (k : Key) :
    ((build B e k).2.pick (index d r k)).cost (hit x (12*T)) = liftBound B e x T H d r k := by
  have hv : ∀ u m, (aggregate (pair B k.1 k.2 u m)).cost (hit x (12*T)) =
      agg (scoreAt B x.p x.g x.j (T+k.1*H+k.2*x.g) u m) := by
    intro u m
    rw [agg_cost]
    apply congrArg agg
    funext i j
    simp only [pair,weight_cost,cost_block hx ht ht' hh,scoreAt]
  simp only [build,index,liftBound,mode]
  split_ifs <;> first | omega | simp only [Four.pick,hv,sub_zero]

theorem geometry_of_check {B x T H e tr} (hc : check B (rowsFor B e) tr = true)
    (hx : Domain B x) (ht : 0 ≤ T) (ht' : T < x.g) (hh : 12*H = hstep B x)
    (d r : ℤ) (hd : 0 ≤ d) (hb : d ≤ 16) :
    (keys.map (liftBound B e x T H d r)).sum ≤ 60 := by
  have h := check_sound hc (rows_ok B e) hx (q:=12*T) (by omega) (by omega) d r hd hb
  unfold score rowsFor at h
  rw [List.map_map] at h
  have he : (fun k => ((build B e k).2.pick (index d r (build B e k).1)).cost
        (hit x (12*T))) = liftBound B e x T H d r :=
    funext (built_cost hx ht ht' hh d r e)
  rw [← he]
  exact h

end Ruzsa.Geo

