import PSplit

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


lemma clamp_lo (x y : ℕ) :
    val (785398*(whole^2)^2 / (whole^2+x*y)^2) * (1+val x*val y)^2 ≤ 785398/10^6 := by
  let t := (whole^2+x*y)^2
  let a := 785398*(whole^2)^2
  have v : ((a/t:ℕ):ℝ) * (t:ℝ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a t
  unfold val
  change ((a/t:ℕ):ℝ)/10^6 * (1+val x*val y)^2 ≤ _
  have e : (t:ℝ) = (whole:ℝ)^4*(1+val x*val y)^2 := by
    dsimp only [t,val,whole]
    push_cast
    ring
  rw [e] at v
  have y₀ : (a:ℝ)=785398*(whole:ℝ)^4 := by unfold a;push_cast;ring
  rw [y₀] at v
  apply le_of_mul_le_mul_left _ (show 0<(whole:ℝ)^4 by unfold whole;norm_num)
  linarith only [v]

lemma clamp_hi (x y : ℕ) :
    785510/10^6 ≤ val (roundUp (785510*(whole^2)^2) ((whole^2+x*y)^2)) *
      (1+val x*val y)^2 := by
  let t := (whole^2+x*y)^2
  let a := 785510*(whole^2)^2
  have pos : 0<t := by unfold t whole;positivity
  have v : (a:ℝ) ≤ (roundUp a t:ℝ) * (t:ℝ) := by exact_mod_cast (roundUp_bounds a pos).1
  change _ ≤ (roundUp a t:ℝ)/10^6 * (1+val x*val y)^2
  have e : (t:ℝ) = (whole:ℝ)^4*(1+val x*val y)^2 := by
    dsimp only [t,val,whole]
    push_cast
    ring
  rw [e] at v
  have y₀ : (a:ℝ)=785510*(whole:ℝ)^4 := by unfold a;push_cast;ring
  rw [y₀] at v
  apply le_of_mul_le_mul_left _ (show 0<(whole:ℝ)^4 by unfold whole;norm_num)
  linarith only [v]

def shift (n h X : ℕ) : ℝ := X / (W n:ℝ) / h

lemma exp_scale (s : Sizing n m q h X) :
    alpha m h * (1+shift n h X)^2 = halfSq (m+1) / (m+1:ℝ) := by
  have hv := s.height
  have hp : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have split : (2:ℝ)^(n-1) = h*W n + (X:ℝ) := by exact_mod_cast s.split
  rw [←half_eq s.odd,split,shift,alpha]
  field_simp
  ring

lemma adjust (s : Sizing n m q h X) (hh : 400≤h) :
    785398/10^6 ≤ alpha m h * (1+shift n h X)^2 ∧
    alpha m h * (1+2*(64/10^6)) * (1+shift n h X)^2 ≤ 785510/10^6 := by
  have s1 := s.wide
  have a : (200000:ℝ)≤m+1 := by
    exact_mod_cast show 200000≤m+1 by have := s.low;nlinarith
  obtain ⟨v,u⟩ := wallis (M:=m+1) (by omega)
  rw [Nat.cast_succ,cLo] at v
  rw [Nat.cast_succ,cHi] at u
  rw [mul_right_comm (alpha m h) (1+2*(64/10^6)),exp_scale s]
  constructor
  · rw [le_div_iff₀ (by positivity)];linarith only [a,v]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [u,a]
end Panels

end
end Furedi.Outer.Design
