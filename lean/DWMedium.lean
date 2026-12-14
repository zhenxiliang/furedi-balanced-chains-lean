import DWScale

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Sizing
variable (s : Sizing n m q h X) (hh : 400≤h) {a b : ℕ}
include s hh

lemma mid_alpha : 78147/10^5 ≤ alpha m h ∧ alpha m h ≤ 78540/10^5 := by
  have a := s.wide
  have p : (400:ℝ)≤h := by exact_mod_cast hh
  have m0 : (200000:ℝ)≤m+1 := by
    exact_mod_cast show 200000≤m+1 by have := s.low;nlinarith
  have l := (wallis (M:=m+1) (by omega)).1
  have r := (ratio_sandwich (M:=m+1) (by omega)).2
  obtain ⟨u,v⟩ := half_sandwich s.split s.rem s.odd
  have k := l.trans_le v
  have y := u.trans r
  rw [cLo,Nat.cast_succ] at k
  rw [cHi,adjustment,Nat.cast_succ] at y
  have j : 20/(640*((m:ℝ)+1)+161) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [m0]
  unfold alpha
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith only [p,k,mul_nonneg (sub_nonneg.mpr p) (show 0≤(h:ℝ) by positivity)]
  linarith only [m0,y,j]

end Sizing

end
end Furedi.Outer.Design
