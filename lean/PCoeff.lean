import PScale

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Panels
open Round Rewire
variable {a b l u r k B N : ℕ} {x y z : ℝ}


namespace Panel
namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (s : Sizing n m q h X)
include E

lemma within : val C.start*val C.rl ≤ shift n h X ∧
    shift n h X ≤ val C.stop*val C.ru := by
  rw [shift,show (X:ℝ)/W n/h=(X:ℝ)/W n * (1/h) by ring]
  exact ⟨mul_le_mul E.low E.inverse.1 (val_pos _) (by positivity),
    mul_le_mul E.up E.inverse.2 (by positivity) (val_pos _)⟩

include s in
lemma rates : val C.cl ≤ alpha m h ∧
    alpha m h * (1+2*(64/10^6)) ≤ val C.cu := by
  obtain ⟨l,u⟩ := adjust s E.height
  have v : 0≤shift n h X := by unfold shift;positivity
  have p : 0 < 1+shift n h X := by positivity
  have a := pow_le_pow_left₀ p.le (add_le_add le_rfl E.within.2) 2
  have b := pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (val_pos _) (val_pos _)))
    (add_le_add le_rfl E.within.1) 2
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos p 2)
    exact (mul_le_mul_of_nonneg_left a (val_pos _)).trans ((clamp_lo _ _).trans l)
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  exact u.trans ((clamp_hi _ _).trans (mul_le_mul_of_nonneg_left b (val_pos _)))

include s in
lemma lamina (hi : i ≤ 4*h) :
    exp (-(val C.cu * ((i:ℝ)/h) * ((i+1:ℝ)/h))) ≤ ratioAt n m i ∧
    ratioAt n m i ≤ exp (-(val C.cl * ((i:ℝ)/h) * ((i+1:ℝ)/h))) := by
  have a := s.mid_relative E.height hi
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr (by have := E.height;omega)
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have lower := bell_lower s.odd (i:=i) a.2.le (by omega) (s.mid_squared E.height hi)
  have upper := bell_upper s.odd a.2.le
  have e : expo m i = alpha m h * ((i:ℝ)/h) * ((i+1:ℝ)/h) := by
    unfold expo alpha
    field_simp
    ring
  obtain ⟨l,u⟩ := E.rates s
  have y : 0 ≤ ((i:ℝ)/h)*((i+1:ℝ)/h) := by positivity
  constructor
  · apply le_trans (b:=exp (-(expo m i*(1+2*(64/10^6)))))
    · rw [exp_le_exp,neg_le_neg_iff,e]
      linarith only [mul_le_mul_of_nonneg_right u y]
    rw [ratioAt,exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) wp,one_mul]
    exact lower
  apply le_trans (b:=exp (-(expo m i)))
  · rw [ratioAt,exp_neg,←one_div,div_le_div_iff₀ wp (exp_pos _),one_mul]
    exact upper
  rw [exp_le_exp,neg_le_neg_iff,e]
  linarith only [mul_le_mul_of_nonneg_right l y]

end Fits

def nearLow (C : Panel) (u : ℕ) := Round.lower (C.cu*u*(u+C.ru)) (whole^3)
def nearHigh (C : Panel) (l : ℕ) := Round.upper (C.cl*l*(l+C.rl)) (whole^3)
namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (s : Sizing n m q h X)
include s E

lemma above (hi : i≤4*h) (hi' : (i:ℝ)/h≤val u) :
    real (C.nearLow u) ≤ ratioAt n m i := by
  have v : ((i:ℝ)+1)/h ≤ val (u+C.ru) := by
    rw [val_add,add_div]
    exact add_le_add hi' E.inverse.2
  refine (valid _ _ (by decide : 0<whole^3)).1.trans (le_trans ?_ (E.lamina s hi).1)
  rw [exp_le_exp,neg_div,neg_le_neg_iff]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hi' (val_pos _)) v
    (by positivity) (mul_nonneg (val_pos _) (val_pos _))).trans_eq ?_
  unfold val whole
  push_cast
  ring

lemma below (hi : i≤4*h) (lo : val l≤(i:ℝ)/h) :
    ratioAt n m i ≤ real (C.nearHigh l) := by
  have v : val (l+C.rl) ≤ ((i:ℝ)+1)/h := by
    rw [val_add,add_div]
    exact add_le_add lo E.inverse.1
  refine (E.lamina s hi).2.trans (le_trans ?_ (valid _ _ (by decide : 0<whole^3)).2)
  rw [exp_le_exp,neg_div,neg_le_neg_iff]
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_left lo (val_pos C.cl))
    v (val_pos _) (mul_nonneg (val_pos _) (by positivity)))
  unfold val whole
  push_cast
  ring

end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
