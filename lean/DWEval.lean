import DWChange

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Sizing
variable (s : Sizing n m q h X) (hh : 10000≤h) {a b : ℕ}
include s hh

open Round

theorem change_bounds (hi : i≤4*h) (l : a*h≤10000*i) (u : 10000*i≤b*h) :
    signed (dlo a b) ≤ (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) -
      layerGap n m i)/W n ∧
    (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) - layerGap n m i)/W n ≤ signed (dhi a b) := by
  obtain ⟨v₁,v₂,v₃,v₄⟩ := s.slope_bounds hh hi
  obtain ⟨w₁,w₂,w₃⟩ := limits hh l u
  obtain ⟨e₁,e₂⟩ := s.rank_bounds hh hi l u
  obtain ⟨t₁,t₂⟩ := change_round a b
  rw [s.slope_eq hh hi]
  have w₄ : a/10000≤ ((i:ℝ)+1)/h :=
    w₁.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have ap := (show (0:ℝ)≤1570/1000 by norm_num).trans v₁
  have aq := (show (0:ℝ)≤2466/1000 by norm_num).trans v₃
  have ar := (nn _).trans e₁
  have plus := mul_le_mul v₁ e₁ (nn _) ap
  have plus' := mul_le_mul v₂ e₂ ar (by norm_num)
  have minus := mul_le_mul
    (mul_le_mul (mul_le_mul v₃ w₁ (by positivity) aq) w₄ (by positivity) (by positivity))
    e₁ (nn _) (by positivity)
  have minus' := mul_le_mul
    (mul_le_mul (mul_le_mul v₄ w₂ (by positivity) (by norm_num)) w₃
      (by positivity) (by positivity))
    e₂ ar (by positivity)
  exact ⟨t₁.trans (sub_le_sub plus minus'),(sub_le_sub plus' minus).trans t₂⟩

end Sizing

end
end Furedi.Outer.Design
