import DWLeaf
import HGSigns
import RWMiddleDefs

/-! Count intervals and a bounded ratio of two integer counts. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

lemma scale_pos : 0 < S := by decide
lemma scale_real : (0:ℝ) < S := Nat.cast_pos.mpr scale_pos

namespace Band
variable {I J P : Band} {x y : ℕ}

lemma Holds.firm (a : I.Holds n x) (b : J.Holds n y) (e : I.hi < J.lo) : x < y := by
  have l := Nat.mul_lt_mul_of_pos_right e (width_pos n)
  exact Nat.lt_of_mul_lt_mul_right (a.2.trans_lt (l.trans_le b.1))

lemma Holds.ordered (a : I.Holds n x) : I.lo ≤ I.hi :=
  Nat.le_of_mul_le_mul_right (a.1.trans a.2) (width_pos _)

lemma Holds.zero_hi (a : I.Holds n x) (e : I.hi = 0) : x = 0 := by
  have b := a.2
  rw [e,zero_mul] at b
  exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right
    (b.trans_eq (zero_mul S).symm) scale_pos)

def ratio (I J : Band) : Band :=
  ⟨min S (I.lo*S/J.hi),
    if J.lo=0 then S else min S (I.hi*S/J.lo+1)⟩

def Rate (P : Band) (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ P.hi ≤ S ∧ (P.lo:ℝ) ≤ x*S ∧ x*S ≤ P.hi

lemma ratio_holds (a : I.Holds n x) (b : J.Holds n y) (h : x ≤ y) (hy : 0 < y) :
    (I.ratio J).Rate ((x:ℝ)/y) := by
  have p : (0:ℝ) < y := Nat.cast_pos.mpr hy
  have q := scale_pos
  have upper : (I.ratio J).hi ≤ S := by unfold ratio; dsimp only;split <;> omega
  have lo : (I.ratio J).lo*y ≤ x*S := by
    have z : (I.ratio J).lo*J.hi ≤ I.lo*S :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    apply Nat.le_of_mul_le_mul_right _ q
    calc
      _ = (I.ratio J).lo*(y*S) := by ring
      _ ≤ (I.ratio J).lo*(J.hi*W n) := Nat.mul_le_mul_left _ b.2
      _ ≤ (I.lo*S)*W n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ z
      _ = (I.lo*W n)*S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ a.1
  have hi : x*S ≤ (I.ratio J).hi*y := by
    have e : x*S ≤ S*y := by rw [mul_comm S]; exact Nat.mul_le_mul_right _ h
    change _ ≤ (if J.lo=0 then S else min S (I.hi*S/J.lo+1))*y
    split
    · exact e
    rename_i hn
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    apply le_min e
    have z := Nat.lt_mul_div_succ (I.hi*S) (Nat.pos_of_ne_zero hn)
    apply Nat.le_of_mul_le_mul_right _ q
    calc
      _ ≤ (I.hi*W n)*S := Nat.mul_le_mul_right _ a.2
      _ = I.hi*S*W n := by ring
      _ ≤ J.lo*(I.hi*S/J.lo+1)*W n := Nat.mul_le_mul_right _ z.le
      _ = (I.hi*S/J.lo+1)*(J.lo*W n) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ b.1).trans_eq (by ring)
  refine ⟨by positivity,(div_le_one p).mpr (by exact_mod_cast h),upper,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ p,div_le_iff₀ p]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

def Realizes (I : Band) (n : ℕ) (x : ℝ) : Prop :=
  (I.lo:ℝ)*W n ≤ x*S ∧ x*S ≤ (I.hi:ℝ)*W n

lemma Holds.real (a : I.Holds n x) : I.Realizes n x :=
  ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩

lemma Realizes.add {u v : ℝ} (a : I.Realizes n u) (b : J.Realizes n v) :
    (I+J).Realizes n (u+v) := by
  simp only [Realizes,lo_add,hi_add,Nat.cast_add,add_mul]
  exact ⟨add_le_add a.1 b.1,add_le_add a.2 b.2⟩

lemma Realizes.approx {u : ℝ} (a : I.Realizes n u) (hw : S ≤ W n)
    (e : |(x:ℝ)-u| ≤ k) : (I.widen k).Holds n x := by
  have w : (S:ℝ) ≤ W n := by exact_mod_cast hw
  have k0 := Nat.cast_nonneg (α:=ℝ) k
  have d := mul_le_mul_of_nonneg_left w k0
  have e₁ := mul_le_mul_of_nonneg_right (abs_le.mp e).1 scale_real.le
  have e₂ := mul_le_mul_of_nonneg_right (abs_le.mp e).2 scale_real.le
  constructor
  · change (I.lo-k)*W n ≤ x*S
    by_cases h : k ≤ I.lo
    · apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
      linarith only [e₁,d,a.1]
    rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    exact Nat.zero_le _
  · change x*S ≤ (I.hi+k)*W n
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
    linarith only [e₂,d,a.2]

end Band

end Furedi.Outer.Design.Middle
