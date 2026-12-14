import DWBounds

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

lemma half_eq (hn : n=2*m+1) :
    ((2^(n-1):ℝ)/(W n:ℝ))^2 = halfSq (m+1) := by
  have h : (m+1).centralBinom = W n * 2 := by
    have e := Nat.choose_symm (show m ≤ n by omega)
    rw [show n-m=m+1 by omega] at e
    rw [Nat.centralBinom,show 2*(m+1) = n+1 by omega,Nat.choose_succ_succ,e,W,
      show n/2=m by omega,mul_two]
  have p : (0:ℝ) < W n := Nat.cast_pos.mpr (width_pos n)
  unfold halfSq
  rw [h,Nat.cast_mul,Nat.cast_ofNat,show n-1=2*m by omega,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ]
  field_simp
  ring

lemma wallis (hm : 256≤M) :
    cLo * M < halfSq M ∧ halfSq M < cHi*((M:ℝ)+1/2) := by
  obtain ⟨a,c⟩ := ratio_sandwich hm
  have t : (256:ℝ)≤M := by exact_mod_cast hm
  constructor
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (show 0<cLo by norm_num [cLo])) a
    unfold adjustment
    linarith only [show 0≤20/(640*(M:ℝ)+160) by positivity]
  refine lt_of_le_of_lt c (mul_lt_mul_of_pos_left ?_ (show 0<cHi by norm_num [cHi]))
  unfold adjustment
  have k : 20/(640*(M:ℝ)+161)<1/4 := by rw [div_lt_iff₀ (by positivity)];linarith
  linarith

/-- The exact quotient is carried as an invariant. -/
structure Sizing (n m q h X : ℕ) : Prop where
  odd : n=2*m+1
  start : 4203≤n
  cut : q+h=m
  split : 2^(n-1)=h*W n+X
  rem : X≤W n
  height : 40≤h
  low : 127*h^2 < 100*(m+1)
  high : 100*(m+1) < 134*h^2

def quotient (n : ℕ) := 2^(n-1) / W n
def surplus (n : ℕ) := 2^(n-1) % W n

lemma quotient_eq (n : ℕ) :
    2^(n-1) = quotient n * W n + surplus n := by
  rw [quotient,surplus,mul_comm,add_comm,Nat.mod_add_div]

lemma sandwich (hn : n=2*m+1) (start : 4203≤n)
    (sp : 2^(n-1) = h*W n + X) (rem : X≤W n) :
    40≤h ∧ 127*h^2 < 100*(m+1) ∧ 100*(m+1) < 134*h^2 := by
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos n)
  have spl : (2:ℝ)^(n-1)=h*W n + (X:ℝ) := by exact_mod_cast sp
  have a : (h:ℝ) ≤ (2:ℝ)^(n-1)/W n := by rw [le_div_iff₀ wp,spl]; exact le_add_of_nonneg_right (by positivity)
  have b : (2:ℝ)^(n-1)/W n ≤ (h:ℝ)+1 := by
    rw [div_le_iff₀ wp,spl,add_mul,one_mul]
    exact add_le_add le_rfl (by exact_mod_cast rem)
  have l := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  have u := pow_le_pow_left₀ (by positivity) b 2
  rw [half_eq hn] at l u
  obtain ⟨v,w⟩ := wallis (M:=m+1) (by omega)
  rw [cLo,Nat.cast_add,Nat.cast_one] at v
  rw [cHi,Nat.cast_add,Nat.cast_one] at w
  have k : (2101:ℝ)≤m := by exact_mod_cast show 2101≤m by omega
  have t : (40:ℝ)≤h := by
    by_contra x
    have z : h ≤ 39 := by
      have e : h<40 := by exact_mod_cast lt_of_not_ge x
      omega
    have ht : (h:ℝ)+1 ≤ 40 := by exact_mod_cast Nat.succ_le_succ z
    linarith only [k,v,u,pow_le_pow_left₀ (by positivity) ht 2]
  have y : 127*(h:ℝ)^2 < 100*((m:ℝ)+1) := by linarith only [k,l,w]
  have z : 100*((m:ℝ)+1) < 134*(h:ℝ)^2 := by
    nlinarith only [v,u,t,mul_nonneg (sub_nonneg.mpr t) (show 0≤(h:ℝ) by positivity)]
  exact ⟨by exact_mod_cast t,by exact_mod_cast y,by exact_mod_cast z⟩

lemma dimensions (hn : n=2*m+1) (start : 4203≤n) :
    Sizing n m (m-quotient n) (quotient n) (surplus n) := by
  have r : surplus n ≤ W n := (Nat.mod_lt _ (width_pos n)).le
  obtain ⟨h,l,u⟩ := sandwich hn start (quotient_eq n) r
  exact ⟨hn,start,Nat.sub_add_cancel (by nlinarith),quotient_eq _,r,h,l,u⟩

end
end Furedi.Outer.Design
