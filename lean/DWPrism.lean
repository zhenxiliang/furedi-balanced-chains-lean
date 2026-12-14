import DWProfile
import HGHighType

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Round

def pl (a b : ℕ) : ℤ :=
  rlo (10000+b) + max (-(rhi 10000:ℤ)) ((rlo (10001-a):ℤ) - scale)

def pu (a b : ℕ) : ℤ :=
  rhi (10000+a) + max (-(rlo 10001:ℤ)) ((rhi (9999-b):ℤ) - scale)

lemma int_nat (a : ℕ) : signed a = real a := by norm_num [signed,real,scale]

lemma add (x y : ℤ) : signed (x+y) = signed x + signed y := by
  simp [signed,add_div]
lemma neg (x : ℤ) : signed (-x) = - signed x := by simp [signed,neg_div]
lemma sub (x y : ℤ) : signed (x-y) = signed x - signed y := by simp [signed,sub_div]
lemma mono {x y : ℤ} : signed x ≤ signed y ↔ x ≤ y := by
  rw [signed,signed,div_le_div_iff_of_pos_right (by norm_num),Int.cast_le]
lemma max_eq (x y : ℤ) : signed (max x y) = max (signed x) (signed y) := by
  rcases le_total x y with p|p
  · rw [max_eq_right p,max_eq_right (mono.mpr p)]
  rw [max_eq_left p,max_eq_left (mono.mpr p)]
lemma min_eq (x y : ℤ) : signed (min x y) = min (signed x) (signed y) := by
  rcases le_total x y with p|p
  · rw [min_eq_left p,min_eq_left (mono.mpr p)]
  rw [min_eq_right p,min_eq_right (mono.mpr p)]
lemma zero : signed 0 = 0 := by simp [signed]
lemma one : signed scale = 1 := by norm_num [signed,scale]
lemma ev_pl (a b : ℕ) : signed (pl a b) =
    real (rlo (10000+b)) + max (-real (rhi 10000)) (real (rlo (10001-a))-1) := by
  rw [pl,add,max_eq,neg,sub,one,int_nat,int_nat,int_nat]
lemma ev_pu (a b : ℕ) : signed (pu a b) =
    real (rhi (10000+a)) + max (-real (rlo 10001)) (real (rhi (9999-b))-1) := by
  rw [pu,add,max_eq,neg,sub,one,int_nat,int_nat,int_nat]
end Round

namespace Base
open Round
variable (D : Base n m q h X long) (hh : 10000≤h) {a b : ℕ}
include D hh

lemma psi_bounds (hi : 0 < i) (left : a*h ≤ 10000*i) (right : 10000*i ≤ b*h)
    (bb : b≤30000) :
    signed (pl a b) ≤ psiRatio n q h X long i ∧
      psiRatio n q h X long i ≤ signed (pu a b) := by
  have s := D.high_size hh
  have im : i ≤ 3*h := by have y := right.trans (Nat.mul_le_mul_right h bb);omega
  have wp := s.rank_bounds hh (show h+i ≤ 4*h by omega)
    (show (10000+a)*h ≤ 10000*(h+i) by rw [add_mul];omega)
    (show 10000*(h+i)≤(10000+b)*h by rw [add_mul];omega)
  have fixed := s.rank_bounds hh (show h+1 ≤ 4*h by omega)
    (show 10000*h≤10000*(h+1) by omega) (show 10000*(h+1)≤10001*h by omega)
  have lower := s.rank_bounds hh (show h-(i-1)≤4*h by omega)
    (show 0*h ≤ 10000*(h-(i-1)) by omega)
    (show 10000*(h-(i-1))≤(10001-a)*h by rw [Nat.sub_mul];omega)
  have upper := s.rank_bounds hh (show h-(i+1)≤4*h by omega)
    (show (9999-b)*h≤10000*(h-(i+1)) by rw [Nat.sub_mul];omega)
    (show 10000*(h-(i+1))≤10000*h by omega)
  obtain ⟨c,d⟩ := D.profile hi (by have := s.width;omega)
  rw [ev_pl,ev_pu]
  exact ⟨(add_le_add wp.1 (max_le_max (neg_le_neg fixed.2)
    (sub_le_sub lower.1 le_rfl))).trans c,d.trans
    (add_le_add wp.2 (max_le_max (neg_le_neg fixed.1) (sub_le_sub upper.2 le_rfl)))⟩

end Base

end
end Furedi.Outer.Design
