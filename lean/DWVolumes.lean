import DWScreen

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

namespace Case.Screen
variable {C : Case} (R : C.Screen h) {t : Bin} (v : C.safe t)
    {I U : Type} [Fintype I] [Fintype U] {A : Book n m q h long I U}
    {F : Flow (Reserve.high h) A} (Z : Axes F)
include R v

lemma early :
    (∀ e<(C.H.grid n h q).N, (C.H.grid n h q).z e < before Z.highRod (q+2)*(C.H.grid n h q).S →
      limit h t.cap + limit h t.right + 8 ≤ ((C.H.grid n h q).box e).a) ∨
    ((C.H.grid n h q).beforeHigh (limit h t.cap + limit h t.right + 8) : ℝ)/(C.H.grid n h q).S ≤
      ((C.L.grid n h q).beforeLow (bottom h t.left) : ℝ)/(C.L.grid n h q).S +
      ((if 27*h < 100*bottom h t.left then (C.lo:ℝ)/100000 else 0) - 1/100000) * (W n*h : ℝ) := by
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
  have margin := R.height
  have small := v.1.1.2.2.2
  rcases v.1.2 with e|e
  · left
    intro i hi _
    have e₁ := of_decide_eq_true (inspect_get e hi)
    have e₂ := (inspect_get R.high_ok hi)
    simp only [island,deep,validBox,Bool.and_eq_true,decide_eq_true_eq] at e₂
    have k := (Nat.mul_le_mul_right h e₁).trans (left h q e₂.1.1.1)
    rw [add_mul,add_mul] at k
    simp only [limit,Atlas.grid,readBox]
    omega
  right
  have k := comparison R.matching.1 e (C.H.scaled_up (n:=n) (q:=q) (h:=h)
    (fun B => if B.a < limit h t.cap + limit h t.right + 8 then B.highMax else 0) _ _
    R.high_ok (fun x a => bridge_high x a _ _ _ margin small))
    (C.L.scaled_down (q:=q) (h:=h)
      (fun B => if B.lowMax < bottom h t.left then B.lowMin else 0) _ _
      R.low (fun x a => bridge_min x a _))
  have add : ((↑(if 2700≤t.left then C.lo else 0:ℕ):ℝ)/100000) ≤
      (if 27*h < 100*bottom h t.left then (C.lo:ℝ)/100000 else 0) := by
    by_cases he : 2700≤t.left
    · have m := Nat.mul_le_mul_right h he
      rw [if_pos he,if_pos (by unfold bottom;omega : 27*h<100*bottom h t.left)]
    rw [if_neg he,Nat.cast_zero,zero_div];split <;> positivity
  change _ / (C.H.parts:ℝ) ≤ _ / (C.L.parts:ℝ) + _
  rw [←R.matching.2]
  rw [Nat.cast_mul,Nat.cast_one] at k
  exact k.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub add le_rfl) (by positivity)))

lemma late :
    (∀ e<(C.H.grid n h q).N, (C.H.grid n h q).z e < before Z.highRod (q+2)*(C.H.grid n h q).S →
      ((C.H.grid n h q).box e).d ≤ limit h t.cap) ∨
    ((C.L.grid n h q).throughLow (limit h t.right) : ℝ)/(C.L.grid n h q).S +
      (C.hi/100000:ℝ) * (W n*h : ℝ) ≤
      ((C.H.grid n h q).throughHigh (limit h t.cap) : ℝ)/(C.H.grid n h q).S := by
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v.2 with e|e
  · left
    intro i hi _
    have e₁ := of_decide_eq_true (inspect_get e hi)
    have e₂ := inspect_get R.high_ok hi
    simp only [island,deep,validBox,Bool.and_eq_true,decide_eq_true_eq] at e₂
    have k := (right h q e₂.1.1.2.2).trans (Nat.mul_le_mul_right h e₁)
    simp only [limit,Atlas.grid,readBox]
    omega
  right
  have k := comparison R.matching.1 e (C.L.scaled_up (n:=n) (q:=q) (h:=h)
    (fun B => if B.lowMin ≤ limit h t.right then B.lowMax else 0) _ _
    R.low (fun x a => bridge_max x a _ (by have := R.high;omega)))
    (C.H.scaled_down (q:=q) (h:=h)
      (fun B => if B.d ≤ limit h t.cap then B.highMin else 0) _ _
      R.high_ok (fun x a => bridge_kept x a _))
  change _ / (C.L.parts:ℝ) + _ ≤ _ / (C.H.parts:ℝ)
  rw [←R.matching.2]
  rw [Nat.cast_mul,Nat.cast_zero,zero_div,zero_sub,neg_mul,←sub_eq_add_neg] at k
  exact le_sub_iff_add_le.mp k

def band : MidInterval Z (C.L.grid n h q) (C.H.grid n h q) (C.lo/100000) (C.hi/100000) where
  a := bottom h t.left
  b := limit h t.right
  cap := limit h t.cap
  limit := by
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at v
    have a := Nat.mul_le_mul_right h v.1.1.2.2.1
    unfold limit;omega
  floor := by
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at v
    have a := Nat.mul_le_mul_right h v.1.1.1
    have := R.high
    unfold limit;omega
  ceiling := by
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at v
    have a := Nat.mul_le_mul_right h v.1.1.2.1
    unfold limit;omega
  early := R.early v Z
  late := R.late v Z

end Case.Screen
end Chart

end
end Furedi.Outer.Design
