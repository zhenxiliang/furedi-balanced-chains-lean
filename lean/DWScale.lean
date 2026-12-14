import DWStart
import DWLower

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

/-- Ratios always refer to the *odd* dimension n=2m+1. -/
def ratioAt (n m i : ℕ) := layerSize n m i / (W n:ℝ)
def alpha (m h : ℕ) := (h:ℝ)^2/(m+1)

lemma half_sandwich (sp : 2^(n-1)=h*W n+X) (hx : X≤W n) (odd : n=2*m+1) :
    (h:ℝ)^2 ≤ halfSq (m+1) ∧ halfSq (m+1) ≤ ((h:ℝ)+1)^2 := by
  rw [←half_eq odd]
  have p : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have k : (2:ℝ)^(n-1)=h*W n + (X:ℝ) := by exact_mod_cast sp
  rw [k]
  exact ⟨pow_le_pow_left₀ (by positivity) ((le_div_iff₀ p).mpr
    (le_add_of_nonneg_right (by positivity))) _,
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p).mpr
      (by rw [add_mul,one_mul];exact add_le_add le_rfl (by exact_mod_cast hx))) _⟩

namespace Sizing
variable (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma alpha_range : 785240/10^6 ≤ alpha m h ∧ alpha m h ≤ 7853982/10^7 := by
  have a := s.wide
  have p : (10000:ℝ)≤h := by exact_mod_cast hh
  have m0 : (100000000:ℝ)≤m+1 := by
    exact_mod_cast show 100000000≤m+1 by have := s.low;nlinarith
  obtain ⟨l,r⟩ := wallis (M:=m+1) (by omega)
  obtain ⟨u,v⟩ := half_sandwich s.split s.rem s.odd
  have k := l.trans_le v
  have y := u.trans_lt r
  rw [cLo,Nat.cast_succ] at k
  rw [cHi,Nat.cast_succ] at y
  unfold alpha
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr p)
      (add_nonneg (show (0:ℝ)≤h by positivity) (show (0:ℝ)≤9000 by norm_num)),
      k,mul_nonneg (sub_nonneg.mpr p) (show 0≤(h:ℝ) by positivity),p]
  linarith only [m0,y]

lemma small_square (hi : i≤4*h) :
    (i:ℝ)^2 ≤ ((m:ℝ)+1)^2 * (1/10^7) := by
  have t : 3163 * i ≤ m+1 := by have := s.low;nlinarith
  have v : 3163*(i:ℝ)≤(m:ℝ)+1 := by exact_mod_cast t
  linarith only [pow_le_pow_left₀ (by positivity) v 2,sq_nonneg (i:ℝ)]

lemma r_bounds (hi : i≤4*h) :
    exp (-(785399/10^6 * ((i:ℝ)/h) * ((i+1:ℝ)/h))) ≤ ratioAt n m i ∧
    ratioAt n m i ≤ exp (-(785240/10^6 * ((i:ℝ)/h) * ((i+1:ℝ)/h))) := by
  have u := s.wide
  have h0 : (0:ℝ)<h := by exact_mod_cast show 0<h by omega
  have w : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have d := bell_upper s.odd (i:=i) (by omega)
  have e := bell_lower s.odd (i:=i) (by omega) (by omega) (s.small_square hh hi)
  have identity : expo m i = alpha m h * ((i:ℝ)/h) * ((i+1:ℝ)/h) := by
    unfold expo alpha
    field_simp
    ring
  obtain ⟨a,b⟩ := s.alpha_range hh
  have b' : alpha m h * (1+2*(1/10^7)) ≤ 785399/10^6 := by linarith
  have c : 0≤((i:ℝ)/h)*((i+1:ℝ)/h) := by positivity
  constructor
  · refine le_trans (b:=exp (-(expo m i*(1+2*(1/10^7))))) ?_ ?_
    · rw [exp_le_exp,neg_le_neg_iff,identity]
      linarith only [mul_le_mul_of_nonneg_right b' c]
    unfold ratioAt
    rw [exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) w,one_mul]
    exact e
  refine le_trans (b:=exp (-(expo m i))) ?_ ?_
  · unfold ratioAt
    rw [exp_neg,←one_div,div_le_div_iff₀ w (exp_pos _),one_mul]
    exact d
  rw [exp_le_exp,neg_le_neg_iff,identity]
  linarith only [mul_le_mul_of_nonneg_right a c]

end Sizing

end
end Furedi.Outer.Design
