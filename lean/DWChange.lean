import DWGapRate

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

def den0 (m i : ℕ) : ℝ := (m+1+(i+1:ℝ))*((m:ℝ)+1-i)
def slopeP (m h i : ℕ) := 2*(h:ℝ)^2*((m:ℝ)+1)/den0 m i
def slopeQ (m h i : ℕ) := 4*(h:ℝ)^4/den0 m i

namespace Sizing
variable (s : Sizing n m q h X) (hh : 10000≤h) {a b : ℕ}
include s hh

lemma den_bounds (hi : i≤4*h) :
    999999/10^6*((m:ℝ)+1)^2 ≤ den0 m i ∧
    den0 m i ≤ 1000001/10^6*((m:ℝ)+1)^2 := by
  have v := s.low
  have p : (10:ℝ)^6 ≤ m+1 := by exact_mod_cast show 10^6≤m+1 by nlinarith
  have j : 1000*((i:ℝ)+1) ≤ (m:ℝ)+1 := by
    exact_mod_cast show 1000*(i+1)≤m+1 by nlinarith
  unfold den0
  constructor
  · linarith only [pow_le_pow_left₀ (by positivity) j 2,Nat.cast_nonneg (α:=ℝ) i,
      Nat.cast_nonneg (α:=ℝ) m]
  have z := mul_le_mul_of_nonneg_right p (show (0:ℝ)≤m+1 by positivity)
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i)
    (show 0≤(i:ℝ)+1 by positivity)]

lemma den_pos (hi : i≤4*h) : 0 < den0 m i :=
  lt_of_lt_of_le (by positivity) (s.den_bounds hh hi).1

lemma slope_bounds (hi : i≤4*h) :
    1570/1000≤slopeP m h i ∧ slopeP m h i≤1571/1000 ∧
    2466/1000≤slopeQ m h i ∧ slopeQ m h i≤2468/1000 := by
  obtain ⟨a,b⟩ := s.alpha_range hh
  unfold alpha at a b
  rw [le_div_iff₀ (by positivity)] at a
  rw [div_le_iff₀ (by positivity)] at b
  obtain ⟨low,high⟩ := s.den_bounds hh hi
  have pos := s.den_pos hh hi
  have p := mul_le_mul_of_nonneg_right a (show (0:ℝ)≤m+1 by positivity)
  have q := mul_le_mul_of_nonneg_right b (show (0:ℝ)≤m+1 by positivity)
  unfold slopeP slopeQ
  rw [le_div_iff₀ pos,div_le_iff₀ pos,le_div_iff₀ pos,div_le_iff₀ pos]
  have z := sq_nonneg ((m:ℝ)+1)
  exact ⟨by linarith only [p,z,high],by linarith only [q,z,low],
    by linarith only [z,high,pow_le_pow_left₀ (by positivity) a 2],
    by linarith only [z,low,pow_le_pow_left₀ (by positivity) b 2]⟩

lemma slope_eq (hi : i≤4*h) :
    (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) - layerGap n m i) / W n =
      slopeP m h i * ratioAt n m i -
        slopeQ m h i * (i/h:ℝ) * (((i:ℝ)+1)/h) * ratioAt n m i := by
  have t := (s.relative hh hi).2
  have a := s.gap_eq t.le
  have b := s.next_gap_eq t
  have e : ((layerGap n m (i+1):ℝ) - layerGap n m i)*den0 m i =
      (2*((m:ℝ)+1)-4*i*(i+1:ℝ))*layerSize n m i := by
    unfold den0
    linarith only [congrArg (fun x : ℝ => x*((m:ℝ)+1+(i+1))) a,
      congrArg (fun x : ℝ => x*((m:ℝ)+1-i)) b]
  have nz := s.den_pos hh hi
  have hp : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  rw [slopeP,slopeQ,ratioAt]
  apply mul_left_cancel₀ nz.ne'
  rw [←mul_div_assoc,←mul_assoc,show den0 m i*(h:ℝ)^2*((layerGap n m (i+1):ℝ)-layerGap n m i) =
    (h:ℝ)^2 * (((layerGap n m (i+1):ℝ) - layerGap n m i)*den0 m i) by ring,e]
  field_simp
  ring

end Sizing

end
end Furedi.Outer.Design
