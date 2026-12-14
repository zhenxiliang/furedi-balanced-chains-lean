import DWLeaf

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
open Rewire
variable {L U a b j t : ℕ} {I J : Band}

def stepR (L U j : ℕ) (I : Band) : Band :=
  ⟨I.lo*(L-j)/(L+j),roundUp (I.hi*(U-j)) (U+j)⟩

def stepD (L U j : ℕ) (I : Band) : Band :=
  ⟨I.lo*(2*j)/(U+j),roundUp (I.hi*(2*j)) (L+j)⟩

def curve (L U : ℕ) : ℕ → Band
  | 0 => Band.constant S
  | i+1 => stepR L U (i+1) (curve L U i)

def grad (L U : ℕ) : ℕ → Band
  | 0 => 0
  | i+1 => stepD L U (i+1) (curve L U i)

lemma under {x y a b : ℕ} (le : I.Holds n x) (hb : 0<b)
    (t : x*a ≤ y*b) : I.lo*a/b * W n ≤ y*S := by
  apply Nat.le_of_mul_le_mul_right _ hb
  linarith only [Nat.mul_le_mul_right (W n) (Nat.div_mul_le_self (I.lo*a) b),
    Nat.mul_le_mul_right a le.1,Nat.mul_le_mul_right S t]

lemma over {x y a b : ℕ} (le : I.Holds n x) (hb : 0<b)
    (t : y*b ≤ x*a) : y*S ≤ roundUp (I.hi*a) b * W n := by
  apply Nat.le_of_mul_le_mul_right _ hb
  linarith only [Nat.mul_le_mul_right (W n) (roundUp_bounds (I.hi*a) hb).1,
    Nat.mul_le_mul_right a le.2,Nat.mul_le_mul_right S t]

lemma slope_inc {x y : ℕ} (v : x ≤ y) (e : y*(m+1-j)=x*(m+1+j)) (lo : L≤m+1) :
    y*(L-j) ≤ x*(L+j) := by
  by_cases k : L≤j
  · simp [Nat.sub_eq_zero_of_le k]
  have p : m+1-j+j=m+1 := Nat.sub_add_cancel (by omega)
  have q : L-j+j=L := Nat.sub_add_cancel (by omega)
  have r : m+1-L+L = m+1 := Nat.sub_add_cancel lo
  linarith only [e,congrArg (y*·) p,congrArg (y*·) q,congrArg (y*·) r,
    congrArg (x*·) r,Nat.mul_le_mul_right (m+1-L) v]

lemma slope_upper {x y : ℕ} (v : x ≤ y) (e : y*(m+1-j)=x*(m+1+j))
    (hi : m+1≤U) (p : j≤m+1) : x*(U+j) ≤ y*(U-j) := by
  have c := Nat.sub_add_cancel (p.trans hi)
  have k := Nat.sub_add_cancel hi
  have l := Nat.sub_add_cancel p
  linarith only [e,congrArg (y*·) c,congrArg (y*·) k,congrArg (y*·) l,
    congrArg (x*·) k,Nat.mul_le_mul_right (U-(m+1)) v]

theorem nextRank (odd : n=2*m+1) (lo : L≤m+1) (hi : m+1≤U) (ht : i<m)
    (p : I.Holds n (n.choose (m-i))) :
    (stepR L U (i+1) I).Holds n (n.choose (m-(i+1))) ∧
      (stepD L U (i+1) I).Holds n (layerGap n m (i+1)) := by
  have eq := middle_step odd ht
  have e : n.choose (m-i)*(m+1-(i+1)) = n.choose (m-(i+1))*(m+1+(i+1)) := by
    rwa [Nat.add_sub_add_right,eq_comm]
  have l : n.choose (m-(i+1)) ≤ n.choose (m-i) := by
    have a := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=m-(i+1)) (by omega)
    rwa [show m-(i+1)+1=m-i by omega] at a
  have a : 0 < L+(i+1) := by omega
  have b : 0 < U+(i+1) := by omega
  refine ⟨⟨under p a (slope_inc l e lo),over p b (slope_upper l e hi (by omega))⟩,?_⟩
  have c : layerGap n m (i+1)*(m+1+(i+1)) = n.choose (m-i)*(2*(i+1)) := by
    have v : layerGap n m (i+1)+n.choose (m-(i+1)) = n.choose (m-i) := by
      rw [layerGap,Nat.add_sub_add_right,Nat.sub_add_cancel l]
    linarith only [eq,congrArg (·*(m+1+(i+1))) v,congrArg (n.choose (m-i)*·) (Nat.sub_add_cancel ht.le)]
  exact ⟨under p b (c.symm.trans_le (Nat.mul_le_mul_left _ (by omega))),
    over p a ((Nat.mul_le_mul_left _ (show L+(i+1) ≤ m+1+(i+1) by omega)).trans_eq c)⟩

theorem widths (odd : n=2*m+1) (lo : L≤m+1) (hi : m+1≤U) (ht : i≤m) :
    (curve L U i).Holds n (n.choose (m-i)) ∧ (grad L U i).Holds n (layerGap n m i) := by
  induction i with
  | zero =>
    have e := Nat.choose_symm (show m≤n by omega)
    rw [show n-m=m+1 by omega] at e
    rw [Nat.sub_zero,curve,grad,layerGap,Nat.sub_zero,Nat.sub_zero,e,Nat.sub_self]
    refine ⟨?_,Band.zero _⟩
    simpa only [W,show n/2=m by omega] using Band.whole n
  | succ i ih => exact nextRank odd lo hi ht (ih (Nat.le_of_succ_le ht)).1

end Middle

end
end Furedi.Outer.Design
