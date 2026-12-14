import DWEval
import DWMedium

/-! Rank, gap and difference bounds using only h ≥ 400. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Real ExactFlow
variable {a b : ℕ}
set_option exponentiation.threshold 4096

namespace Medium

structure Zone (h a b : ℕ) : Prop where
  left_lo : 1100*h ≤ 10000*a
  left_hi : 10000*a ≤ 1300*h
  right_lo : 8740*h ≤ 10000*b
  right_hi : 10000*b ≤ 8930*h

end Medium

namespace Sizing
variable (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

lemma mid_relative (hi : i ≤ 4*h) : 125*i ≤ m+1 ∧ i < m := by
  have a := s.low
  have b := Nat.mul_le_mul_right h hh
  rw [sq] at a
  omega

lemma mid_squared (hi : i ≤ 4*h) :
    (i:ℝ)^2 ≤ ((m:ℝ)+1)^2 * (64/10^6) := by
  have v : 125*(i:ℝ) ≤ m+1 := by exact_mod_cast (s.mid_relative hh hi).1
  linarith only [pow_le_pow_left₀ (by positivity) v 2]

lemma mid_ratio (hi : i ≤ 4*h) :
    exp (-(78551/10^5 * ((i:ℝ)/h) * ((i+1:ℝ)/h))) ≤ ratioAt n m i ∧
    ratioAt n m i ≤ exp (-(78147/10^5 * ((i:ℝ)/h) * ((i+1:ℝ)/h))) := by
  have a := s.mid_relative hh hi
  have hp : (0:ℝ)<h := by exact_mod_cast show 0<h by omega
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos n)
  have lower := bell_lower s.odd (i:=i) (by omega) (by omega) (s.mid_squared hh hi)
  have upper := bell_upper s.odd (Nat.le_of_lt a.2)
  have e : expo m i = alpha m h * ((i:ℝ)/h) * ((i+1:ℝ)/h) := by
    unfold expo alpha
    field_simp
    ring
  obtain ⟨l,u⟩ := s.mid_alpha hh
  have u' : alpha m h * (1+2*(64/10^6)) ≤ 78551/10^5 := by linarith
  have y : 0 ≤ ((i:ℝ)/h)*((i+1:ℝ)/h) := by positivity
  constructor
  · apply le_trans (b:=exp (-(expo m i*(1+2*(64/10^6)))))
    · rw [exp_le_exp,neg_le_neg_iff,e]
      linarith only [mul_le_mul_of_nonneg_right u' y]
    rw [ratioAt,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) wp,one_mul]
    exact lower
  apply le_trans (b:=exp (-(expo m i)))
  · rw [ratioAt,exp_neg,← one_div,div_le_div_iff₀ wp (exp_pos _),one_mul]
    exact upper
  rw [exp_le_exp,neg_le_neg_iff,e]
  linarith only [mul_le_mul_of_nonneg_right l y]

lemma mid_gap_rate (hi : i ≤ 4*h) :
    156294/10^5 ≤ 2*(h:ℝ)^2/((m:ℝ)+1-i) ∧
    2*(h:ℝ)^2/((m:ℝ)+1-i) ≤ 158400/10^5 := by
  obtain ⟨e,y⟩ := s.mid_relative hh hi
  have v : 125*(i:ℝ) ≤ m+1 := by exact_mod_cast e
  have p : 0 < (m:ℝ)+1-i := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨l,u⟩ := s.mid_alpha hh
  unfold alpha at l u
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_le_iff₀ (by positivity)] at u
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · linarith only [l,Nat.cast_nonneg (α:=ℝ) i]
  linarith only [u,v,Nat.cast_nonneg (α:=ℝ) m]

lemma mid_gap_product (hi : i ≤ 4*h) :
    h*(layerGap n m i:ℝ)/W n =
      2*(h:ℝ)^2/((m:ℝ)+1-i) * (i/h:ℝ)*ratioAt n m i := by
  have r := (s.mid_relative hh hi).2
  have p : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  have z : (i:ℝ) < m := by exact_mod_cast r
  have d : 0 < (m:ℝ)+1-i := by linarith
  have w : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos n)
  have e := s.gap_eq r.le
  unfold ratioAt
  field_simp
  linarith only [congrArg (fun x : ℝ => (h:ℝ)^2*(W n)*x) e]

lemma mid_den (hi : i ≤ 4*h) :
    999936/10^6*((m:ℝ)+1)^2 ≤ den0 m i ∧
    den0 m i ≤ 1000005/10^6*((m:ℝ)+1)^2 := by
  have a := s.low
  have p : (200000:ℝ) ≤ m+1 := by
    exact_mod_cast show 200000 ≤ m+1 by have := Nat.pow_le_pow_left hh 2;omega
  have t : (i:ℝ) ≤ m := by exact_mod_cast (s.mid_relative hh hi).2.le
  unfold den0
  constructor
  · linarith only [s.mid_squared hh hi,t]
  have z := mul_le_mul_of_nonneg_right p (show (0:ℝ)≤m+1 by positivity)
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (show 0≤(i:ℝ)+1 by positivity)]

lemma mid_den_pos (hi : i ≤ 4*h) : 0 < den0 m i :=
  lt_of_lt_of_le (by positivity) (s.mid_den hh hi).1

lemma mid_slope_rate (hi : i ≤ 4*h) :
    1562/1000 ≤ slopeP m h i ∧ slopeP m h i ≤ 1571/1000 ∧
    2440/1000 ≤ slopeQ m h i ∧ slopeQ m h i ≤ 2468/1000 := by
  obtain ⟨a,b⟩ := s.mid_alpha hh
  unfold alpha at a b
  rw [le_div_iff₀ (by positivity)] at a
  rw [div_le_iff₀ (by positivity)] at b
  obtain ⟨low,high⟩ := s.mid_den hh hi
  have pos := s.mid_den_pos hh hi
  have p := mul_le_mul_of_nonneg_right a (show 0≤(m:ℝ)+1 by positivity)
  have y := mul_le_mul_of_nonneg_right b (show 0≤(m:ℝ)+1 by positivity)
  unfold slopeP slopeQ
  rw [le_div_iff₀ pos,div_le_iff₀ pos,le_div_iff₀ pos,div_le_iff₀ pos]
  have z := sq_nonneg ((m:ℝ)+1)
  exact ⟨by linarith only [p,z,high],by linarith only [y,z,low],
    by linarith only [z,high,pow_le_pow_left₀ (by positivity) a 2],
    by linarith only [z,low,pow_le_pow_left₀ (by positivity) b 2]⟩

lemma mid_slope (hi : i ≤ 4*h) :
    (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) - layerGap n m i) / W n =
      slopeP m h i * ratioAt n m i -
        slopeQ m h i * (i/h:ℝ) * (((i:ℝ)+1)/h) * ratioAt n m i := by
  have t := (s.mid_relative hh hi).2
  have a := s.gap_eq t.le
  have b := s.next_gap_eq t
  have e : ((layerGap n m (i+1):ℝ) - layerGap n m i)*den0 m i =
      (2*((m:ℝ)+1)-4*i*(i+1:ℝ))*layerSize n m i := by
    unfold den0
    linarith only [congrArg (fun x : ℝ => x*((m:ℝ)+1+(i+1))) a,
      congrArg (fun x : ℝ => x*((m:ℝ)+1-i)) b]
  have nz := s.mid_den_pos hh hi
  have hp : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  rw [slopeP,slopeQ,ratioAt]
  apply mul_left_cancel₀ nz.ne'
  rw [← mul_div_assoc,← mul_assoc,show den0 m i*(h:ℝ)^2*((layerGap n m (i+1):ℝ)-layerGap n m i) =
    (h:ℝ)^2 * (((layerGap n m (i+1):ℝ) - layerGap n m i)*den0 m i) by ring,e]
  field_simp
  ring

end Sizing

end Furedi.Outer.Design
