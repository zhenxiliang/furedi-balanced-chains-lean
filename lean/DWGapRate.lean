import DWRank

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

lemma gap_rate (hi : i≤4*h) :
    157048/10^5 ≤ 2*(h:ℝ)^2/((m:ℝ)+1-i) ∧
    2*(h:ℝ)^2/((m:ℝ)+1-i) ≤ 157131/10^5 := by
  obtain ⟨v,y⟩ := s.relative hh hi
  have vn : 100000*(i:ℝ) ≤ 32*((m:ℝ)+1) := by exact_mod_cast v
  have pos : 0<(m:ℝ)+1-i := by
    have t : (i:ℝ)<m := by exact_mod_cast y
    linarith
  obtain ⟨u,w⟩ := s.alpha_range hh
  unfold alpha at u w
  rw [le_div_iff₀ (by positivity)] at u
  rw [div_le_iff₀ (by positivity)] at w
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · linarith only [u,Nat.cast_nonneg (α:=ℝ) i]
  linarith only [w,vn,Nat.cast_nonneg (α:=ℝ) m]

lemma gap_prod (hi : i≤4*h) :
    h*(layerGap n m i:ℝ)/W n =
      2*(h:ℝ)^2/((m:ℝ)+1-i) * (i/h:ℝ)*ratioAt n m i := by
  have h0 : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  have p : (i:ℝ)<m := by exact_mod_cast (s.relative hh hi).2
  have k := s.gap_eq (i:=i) (by have := s.wide;omega)
  rw [ratioAt]
  have pos : 0<(m:ℝ)+1-i := by linarith
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  field_simp
  linarith only [congrArg (fun x : ℝ => (h:ℝ)^2*W n*x) k]

theorem gap_bounds (hi : i≤4*h) (l : a*h≤10000*i) (u : 10000*i≤b*h) :
    real (glo a b) ≤ h*(layerGap n m i:ℝ)/W n ∧
    h*(layerGap n m i:ℝ)/W n ≤ real (ghi a b) := by
  obtain ⟨a₁,a₂⟩ := s.gap_rate hh hi
  obtain ⟨b₁,b₂,_⟩ := limits hh l u
  obtain ⟨c₁,c₂⟩ := s.rank_bounds hh hi l u
  obtain ⟨x₁,x₂⟩ := gap_round a b
  rw [s.gap_prod hh hi]
  have z := le_trans (show (0:ℝ)≤157048/10^5 by norm_num) a₁
  exact ⟨x₁.trans (mul_le_mul (mul_le_mul a₁ b₁ (by positivity) z) c₁
     (nn _) (by positivity)),
    (mul_le_mul (mul_le_mul a₂ b₂ (by positivity) (by positivity)) c₂
      ((nn _).trans c₁) (by positivity)).trans x₂⟩

end Sizing

end
end Furedi.Outer.Design
