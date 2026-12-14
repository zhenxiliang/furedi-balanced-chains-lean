import DWGap
import NCExp

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

lemma middle_step (odd : n=2*m+1) (hi : i<m) :
    n.choose (m-(i+1)) * (m+1+(i+1)) = n.choose (m-i) * (m-i) := by
  have a := Nat.choose_succ_right_eq n (m-(i+1))
  rwa [show m-(i+1)+1 = m-i by omega,show n-(m-(i+1))=m+1+(i+1) by omega,eq_comm] at a

lemma exp_step_upper (hx : 0 < x) (hy : 0≤y) :
    (x-y)*exp (2*y/x) ≤ x+y := by
  have a := mul_le_mul_of_nonneg_left
    (Concentration.next_upper (show 0≤2*y/x by positivity)) hx.le
  have e : x*(2*y/x) = 2*y := mul_div_cancel₀ _ hx.ne'
  linarith only [a,e,congrArg (· * exp (2*y/x)) e]

def expo (m i : ℕ) : ℝ := (i:ℝ)*(i+1)/(m+1)
def layerSize (n m i : ℕ) : ℝ := n.choose (m-i)

lemma bell_upper (odd : n=2*m+1) (hi : i≤m) :
    layerSize n m i * exp (expo m i) ≤ W n := by
  induction i with
  | zero =>
    simp [layerSize,expo,W,show n/2=m by omega]
  | succ i ih =>
    have t : i<m := hi
    have k : layerSize n m (i+1)*((m:ℝ)+1+(i+1)) =
        layerSize n m i * ((m:ℝ)+1-(i+1)) := by
      rw [show (m:ℝ)+1-(i+1) = (↑(m-i:ℕ):ℝ) by rw [Nat.cast_sub t.le];ring]
      unfold layerSize
      exact_mod_cast middle_step odd t
    have a := exp_step_upper (show 0 < (m:ℝ)+1 by positivity)
      (show 0≤(i:ℝ)+1 by positivity)
    have b : layerSize n m (i+1)*exp (2*((i:ℝ)+1)/(m+1)) ≤ layerSize n m i := by
      have z : (0:ℝ)≤layerSize n m i := by unfold layerSize;positivity
      apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1+(i+1) by positivity)
      linarith only [congrArg (· * exp (2*((i:ℝ)+1)/(m+1))) k,
        mul_le_mul_of_nonneg_left a z]
    rw [show expo m (i+1) = 2*((i:ℝ)+1)/(m+1)+expo m i by
      unfold expo;push_cast;ring,exp_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans (ih t.le)

namespace Sizing
variable (e : Sizing n m q h X)
include e

lemma spare : n.choose (q-1) + n.choose (q+2) ≤ W n := by
  have ht := e.height
  have hm := e.high
  have c := e.cut
  have n1 : (40:ℝ)≤h := by exact_mod_cast ht
  have m1 : 100*((m:ℝ)+1)<134*(h:ℝ)^2 := by exact_mod_cast hm
  have l : 74/100 ≤ expo m (h+1) := by
    unfold expo
    rw [le_div_iff₀ (by positivity),Nat.cast_succ]
    nlinarith only [m1,n1,sq_nonneg (h:ℝ)]
  have r : 68/100 ≤ expo m (h-2) := by
    unfold expo
    rw [le_div_iff₀ (by positivity),Nat.cast_sub (by omega : 2≤h)]
    norm_num
    nlinarith only [m1,n1,mul_le_mul_of_nonneg_right n1 (Nat.cast_nonneg h)]
  have a : 208/100 ≤ exp (expo m (h+1)) :=
    (Concentration.exp_small_rational 64 (a:=74/100) (by norm_num) (by norm_num)
      (by decide)).trans (exp_le_exp.mpr l)
  have b : 196/100 ≤ exp (expo m (h-2)) :=
    (Concentration.exp_small_rational 64 (a:=68/100) (by norm_num) (by norm_num)
      (by decide)).trans (exp_le_exp.mpr r)
  have q1 := e.width
  have v := (mul_le_mul_of_nonneg_left a
    (show (0:ℝ) ≤ layerSize n m (h+1) by unfold layerSize;positivity)).trans
      (bell_upper e.odd (by omega))
  have w := (mul_le_mul_of_nonneg_left b
    (show (0:ℝ) ≤ layerSize n m (h-2) by unfold layerSize;positivity)).trans
      (bell_upper e.odd (by omega))
  unfold layerSize at v w
  rw [show m-(h+1)=q-1 by omega] at v
  rw [show m-(h-2)=q+2 by omega] at w
  have y : (n.choose (q-1):ℝ) + n.choose (q+2) ≤ W n := by
    linarith only [v,w,Nat.cast_nonneg (α:=ℝ) (W n)]
  exact_mod_cast y

end Sizing

end
end Furedi.Outer.Design
