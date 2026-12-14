import DWSize

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Sizing
variable (e : Sizing n m q h X)
include e

lemma near : 5*h^2≤2*n := by
  have l := e.low
  have s := e.odd
  have t := e.height
  nlinarith

lemma wide : 50*h ≤ m := by
  have l := e.low
  have t := e.height
  nlinarith

lemma width : 49*h ≤ q := by have := e.wide;have := e.cut;omega
lemma safe : 44*n ≤ 100*(m-3*h-8) := by
  have := e.odd;have := e.wide;have := e.height;omega

lemma params_low : 43*n≤100*q := by
  have := e.odd;have := e.wide;have := e.height;have := e.cut;omega

lemma diff (p : ℕ) (l : q≤p) (u : p≤q+1) :
    n.choose p - n.choose (p-1) ≤ n.choose (p+1) - n.choose p := by
  let t := m-p
  have s := e.odd
  have t1 := e.height
  have k := e.cut
  have p1 := e.width
  have t2 := e.high
  have t3 : 0<p := by omega
  have eq : n = 2*p+2*t+1 := by unfold t;omega
  have t4 : h≤t+1 := by unfold t;omega
  have d : m+1 ≤ 2*t*(t+1) := by
    nlinarith [Nat.mul_le_mul t4 t4]
  have first := Nat.choose_succ_right_eq n (p-1)
  rw [Nat.sub_add_cancel t3,show n-(p-1)=p+2*t+2 by omega] at first
  have second := Nat.choose_succ_right_eq n p
  rw [show n-p=p+2*t+1 by omega] at second
  suffices v : n.choose p + n.choose p ≤ n.choose (p+1) + n.choose (p-1) by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p+1)*(p+2*t+2) by positivity)
  linarith only [congrArg (·*(p+1)) first,congrArg (·*(p+2*t+2)) second,
    Nat.mul_le_mul_left (n.choose p) d,
    congrArg (·*(n.choose p)) (show m = p+t by omega)]

lemma six (r : ℕ) (pos : q-5 ≤ r) (stop : r≤q) :
    10*n.choose (r+1) ≤ 11*n.choose r := by
  have t := e.height
  have l := e.width
  have h0 := e.cut
  have n0 := e.odd
  have a : 10*(n-r)≤11*(r+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_succ r)
  rw [mul_assoc,Nat.choose_succ_right_eq]
  linarith only [Nat.mul_le_mul_left (n.choose r) a]

lemma space : n.choose (q+1) ≤ n.choose q + n.choose (q-5) := by
  have t := e.height
  have l := e.width
  have s (a : ℕ) (u : a≤5) : 10*n.choose (q+1-a) ≤ 11*n.choose (q-a) := by
    rw [show q+1-a=q-a+1 by omega]
    exact e.six _ (by omega) (by omega)
  have y := e.six q (by omega) le_rfl
  have e1 := s 1 (by decide)
  rw [show q+1-1 = q by omega] at e1
  have e2 := s 2 (by decide)
  rw [show q+1-2 = q-1 by omega] at e2
  have e3 := s 3 (by decide)
  rw [show q+1-3 = q-2 by omega] at e3
  have e4 := s 4 (by decide)
  rw [show q+1-4 = q-3 by omega] at e4
  have e5 := s 5 (by decide)
  rw [show q+1-5 = q-4 by omega] at e5
  linarith only [y,e1,e2,e3,e4,e5,Nat.zero_le (n.choose (q-5))]

end Sizing

end
end Furedi.Outer.Design
