import DWAtlas

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Chart
open Round
variable {f g : ℕ → ℕ} {a b l u d e P k : ℕ}

def area (v : Box → ℕ) : ℕ → List Box → ℕ
  | _,[] => 0
  | k,x::xs => (if k=0 then 0 else v x) + area v (k-1) xs

lemma area_sum (v : Box → ℕ) (k : ℕ) (xs : List Box) : area v k xs =
    ∑ i ∈ range xs.length, if i<k then v (atBox xs i) else 0 := by
  induction xs generalizing k with
  | nil => simp [area]
  | cons x xs ih =>
    rw [area,List.length_cons,sum_range_succ',ih,add_comm]
    simp only [atBox,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [show (i+1<k) = (i < k-1) from propext (by omega)]
    split <;> split <;> first | rfl | omega

namespace Atlas
variable (T : Atlas)
def up (v : Box → ℕ) := area v T.table.length T.table
def down (v : Box → ℕ) := area v T.whole T.table
lemma up_sum (v : Box → ℕ) :
    T.up v = ∑ i∈range T.table.length,v (atBox T.table i) := by
  rw [up,area_sum]
  exact sum_congr rfl fun _ h => if_pos (mem_range.mp h)

lemma scaled_up (f v : Box → ℕ) (p : Box → Bool) (ok : inspect (fun _ => p) T.table)
    (le : ∀ x,p x → f (readBox h q x)*10000 ≤ h*v x) :
    (T.grid n h q).upper f * 10000 ≤ W n * h * T.up v := by
  rw [Grid.upper,T.up_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [T.width,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (le _ (inspect_get ok (mem_range.mp hj)))

lemma scaled_down (f v : Box → ℕ) (p : Box → Bool) (ok : inspect (fun _ => p) T.table)
    (le : ∀ x,p x → h*v x ≤ f (readBox h q x)*10000) :
    W n * h * T.down v ≤ (T.grid n h q).lower f * 10000 := by
  rw [Grid.lower,down,area_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [T.width]
  change W n * h * (if j<T.whole then _ else _) ≤
    (if decide (j<T.whole) then W n*f (readBox h q (atBox T.table j)) else 0)*10000
  by_cases k : j<T.whole
  · rw [if_pos k,if_pos (decide_eq_true k),mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (le _ (inspect_get ok (mem_range.mp hj)))
  simp [k]

end Atlas

lemma min_gap (u : b≤30000) (v : a≤30000) :
    h*(a-b) ≤ (cut h q a-(cut h q b-1))*10000 := by
  have x := left h q v
  have y := right h q u
  rw [Nat.mul_sub,mul_comm h a,mul_comm h b,Nat.sub_mul]
  omega

lemma max_gap (u : a≤30000) (v : b≤30000) :
    ((cut h q a-1)-cut h q b)*10000 ≤ h*(a-b) := by
  have x := right h q u
  have y := left h q v
  rw [Nat.mul_sub,mul_comm h a,mul_comm h b,Nat.sub_mul]
  omega

def validBox (B : Box) : Bool :=
  decide (B.a≤30000 ∧ B.c≤30000 ∧ B.d≤30000)
def regular (B : Box) : Bool := validBox B && decide (B.b≤30000)
def trim (B : Box) : Bool := regular B &&
  decide (B.b≤1400 ∧ 900≤B.lowMin ∧ B.lowMax≤4600)
def deep (B : Box) : Bool := validBox B && decide (2500≤B.c)
lemma trim_ok {B : Box} (v : trim B) :
    100*(readBox h q B).b ≤ 14*h ∧ 9*h≤100*(readBox h q B).lowMin ∧
    100*(readBox h q B).lowMax ≤ 46*h := by
  simp only [trim,regular,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨e,f,g⟩,k⟩,z,u,u'⟩ := v
  have a := (right h q k).trans (Nat.mul_le_mul_right h z)
  have b := (Nat.mul_le_mul_left h u).trans (min_gap (q:=q) k f)
  have c := (max_gap (h:=h) (q:=q) g e).trans (Nat.mul_le_mul_left h u')
  simp only [Box.lowMin,Box.lowMax,readBox]
  omega

lemma deep_ok {B : Box} (v : deep B) : h≤4*(readBox h q B).c := by
  simp only [deep,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  have e := (Nat.mul_le_mul_right h v.2).trans (left h q v.1.2.1)
  simp only [readBox]
  omega

end Chart

end
end Furedi.Outer.Design
