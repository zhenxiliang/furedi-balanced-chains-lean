import DWNumeric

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
omit s in
lemma limits (l : a*h≤10000*i) (u : 10000*i≤b*h) :
    (a/10000:ℝ)≤(i:ℝ)/h ∧ (i:ℝ)/h≤b/10000 ∧ ((i:ℝ)+1)/h≤((b:ℝ)+1)/10000 := by
  have v : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  rw [div_le_div_iff₀ (by norm_num) v,div_le_div_iff₀ v (by norm_num),
    div_le_div_iff₀ v (by norm_num)]
  have e : (i+1)*10000 ≤ (b+1)*h := by rw [add_mul,add_mul,one_mul,one_mul,mul_comm i];omega
  exact ⟨by exact_mod_cast l.trans_eq (Nat.mul_comm _ _),
    by exact_mod_cast (Nat.mul_comm i _).trans_le u,by exact_mod_cast e⟩

theorem rank_bounds (hi : i≤4*h) (l : a*h≤10000*i) (u : 10000*i≤b*h) :
    real (rlo b) ≤ ratioAt n m i ∧ ratioAt n m i ≤ real (rhi a) := by
  obtain ⟨k₁,k₂⟩ := s.r_bounds hh hi
  obtain ⟨xl,xu,xs⟩ := limits hh l u
  have zl : a/10000≤ ((i:ℝ)+1)/h :=
    xl.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  constructor
  · refine (valid _ _ (by decide : 0<10^14)).1.trans (le_trans ?_ k₁)
    rw [exp_le_exp,neg_div,neg_le_neg_iff]
    push_cast
    refine (mul_le_mul (mul_le_mul_of_nonneg_left xu (by positivity)) xs
      (by positivity) (by positivity)).trans_eq ?_
    ring
  refine k₂.trans (le_trans ?_ (valid _ _ (by decide : 0<10^14)).2)
  rw [exp_le_exp,neg_div,neg_le_neg_iff]
  push_cast
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_left xl (show
    0≤(785240/10^6:ℝ) by positivity)) zl (by positivity) (by positivity))
  ring

lemma relative (hi : i≤4*h) : 100000*i ≤ 32*(m+1) ∧ i<m := by
  have l := s.low
  have v := s.wide
  exact ⟨by nlinarith,by omega⟩

omit hh in
lemma gap_eq (hi : i≤m) :
    (layerGap n m i:ℝ) * ((m:ℝ)+1-i) = 2*i * layerSize n m i := by
  have j := s.odd
  have c : m=n/2 := by omega
  have e := Nat.choose_succ_right_eq n (m-i)
  rw [show m-i+1=m+1-i by omega,show n-(m-i)=m+1+i by omega] at e
  have z : n.choose (m-i) ≤ n.choose (m+1-i) := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · simpa only [Nat.sub_zero] using (le_of_eq
        ((Nat.choose_symm (show m≤n by omega)).symm.trans (by rw [show n-m=m+1 by omega])))
    rw [show m+1-i=m-i+1 by omega]
    exact Nat.choose_le_succ_of_lt_half_left (by omega)
  rw [layerGap,Nat.cast_sub z,layerSize]
  have w := congrArg (fun x : ℕ => (x:ℝ)) e
  push_cast [show i≤m+1 by omega] at w
  linarith only [w]

omit hh in
lemma next_gap_eq (hi : i<m) :
    (layerGap n m (i+1):ℝ) * ((m:ℝ)+1+(i+1)) = 2*(i+1:ℝ) * layerSize n m i := by
  have c := s.odd
  have v : m=n/2 := by omega
  rw [layerGap,show m+1-(i+1)=m-i by omega,Nat.cast_sub (show n.choose (m-(i+1))≤
    n.choose (m-i) by
    have a := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=m-(i+1)) (by omega)
    rwa [show m-(i+1)+1=m-i by omega] at a),layerSize]
  have e : (n.choose (m-(i+1)):ℝ) * ((m:ℝ)+1+(i+1)) = n.choose (m-i) * (↑(m-i:ℕ):ℝ) := by
    exact_mod_cast middle_step s.odd hi
  rw [Nat.cast_sub hi.le] at e
  linarith only [e]

end Sizing

end
end Furedi.Outer.Design
