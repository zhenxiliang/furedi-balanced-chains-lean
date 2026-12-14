import DWBell

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

lemma e2 (p : 0≤x) : 1+x+x^2/2 ≤ exp x := by
  let g (u : ℝ) := exp u - (1+u+u^2/2)
  let d (u : ℝ) := exp u - (u+1)
  have der (u) : HasDerivAt g (d u) u := by
    have t := hasDerivAt_id' u
    have a := (hasDerivAt_exp u).sub
      (((hasDerivAt_const u (1:ℝ)).add t).add ((t.pow 2).div_const 2))
    exact a.congr_deriv (by dsimp [d];ring)
  have v := Concentration.monotone_zero der
    (fun u _ => sub_nonneg.mpr (add_one_le_exp u)) p
  dsimp [g] at v
  linarith [exp_zero]

lemma improve (p : 0≤x) (h : x≤1/2) :
    1+x ≤ (1-x)*exp (2*x*(1+2*x^2)) := by
  have t := e2 (show 0≤2*x*(1+2*x^2) by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by linarith))
  have v : 0≤1+2*x-4*x^2+4*x^3-4*x^4 := by
    nlinarith only [h,p,mul_le_mul_of_nonneg_right h p,
      mul_nonneg (pow_nonneg p 3) (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (pow_nonneg p 3) v]

lemma exp_step_lower (hx : 0<x) (hy : 0≤y) (half : 2*y≤x)
    (a : (y/x)^2 ≤ z) :
    x+y ≤ (x-y)*exp (2*y/x*(1+2*z)) := by
  have p := div_nonneg hy hx.le
  have q : y/x≤1/2 := by rw [div_le_iff₀ hx];linarith
  have l := mul_le_mul_of_nonneg_left (improve p q) hx.le
  rw [←mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ hx.ne',
    mul_sub,mul_one,mul_div_cancel₀ _ hx.ne',←mul_div_assoc] at l
  exact l.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [a]) (by positivity)))
    (by linarith))

lemma bell_lower (odd : n=2*m+1) (hi : i≤m) (hi' : 2*i≤m+1)
    (a : (i:ℝ)^2 ≤ ((m:ℝ)+1)^2*z) :
    (W n:ℝ) ≤ layerSize n m i * exp (expo m i*(1+2*z)) := by
  induction i with
  | zero => simp [layerSize,expo,W,show n/2=m by omega]
  | succ i ih =>
    have x := Nat.cast_nonneg (α:=ℝ) i
    rw [Nat.cast_succ] at a
    have h0 := ih (by omega) (by omega) (by nlinarith only [x,a])
    have h1 := exp_step_lower (show 0 < (m:ℝ)+1 by positivity)
      (show 0≤(i:ℝ)+1 by positivity) (by exact_mod_cast hi')
      (z:=z) (by rw [div_pow,div_le_iff₀' (by positivity)];exact a)
    have b : layerSize n m (i+1)*((m:ℝ)+1+(i+1)) =
        layerSize n m i * ((m:ℝ)+1-(i+1)) := by
      rw [show (m:ℝ)+1-(i+1) = (↑(m-i:ℕ):ℝ) by rw [Nat.cast_sub (by omega : i≤m)];ring]
      unfold layerSize
      exact_mod_cast middle_step odd hi
    have g : layerSize n m i ≤ layerSize n m (i+1)*exp (2*((i:ℝ)+1)/(m+1)*(1+2*z)) := by
      have v : (0:ℝ)≤layerSize n m (i+1) := by unfold layerSize;positivity
      apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1-(i+1) by
        have : (i:ℝ) < m := by exact_mod_cast hi
        linarith)
      linarith only [b,mul_le_mul_of_nonneg_left h1 v]
    rw [show expo m (i+1) = 2*((i:ℝ)+1)/(m+1)+expo m i by
      unfold expo;push_cast;ring,add_mul (2*((i:ℝ)+1)/(m+1)),exp_add,←mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_right g (exp_pos _).le)

end
end Furedi.Outer.Design
