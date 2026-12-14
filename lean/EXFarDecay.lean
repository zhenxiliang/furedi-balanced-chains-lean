import EXFarDefs

/-!
# Small-rank and distant-tail estimates for the long jumps

A comparison of two consecutive blocks of floor(n/20) binomial ratios
avoids logarithmic approximations. All endpoint checks use rational powers.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private lemma block_growth {C : ℝ} (hn : 3000 ≤ n) (hc : 0 ≤ C)
    (h0 : (3020:ℝ)^k ≤ C^150) (h1 : (152/151:ℝ)^k ≤ C) :
    (n:ℝ)^k ≤ C^(n/20) := by
  let t := n/20
  have ht : 150 ≤ t := by dsimp [t];omega
  have e : (n:ℝ) ≤ 20*((t:ℝ)+1) := by exact_mod_cast (by dsimp [t];omega : n ≤ 20*(t+1))
  apply (pow_le_pow_left₀ (by positivity) e k).trans
  change _ ≤ C^t
  clear e
  clear_value t
  induction t, ht using Nat.le_induction with
  | base => norm_num; exact h0
  | succ t ht ih =>
    have h : (150:ℝ) ≤ t := by exact_mod_cast ht
    have a : 20*(((t+1:ℕ):ℝ)+1) ≤ (152/151)*(20*((t:ℝ)+1)) := by
      push_cast
      linarith
    apply (pow_le_pow_left₀ (by positivity) a k).trans
    rw [mul_pow,pow_succ']
    exact mul_le_mul h1 ih (by positivity) hc

private lemma block_twenty_one (hn : 3000 ≤ n) :
    (n:ℝ)^21 ≤ (16/5:ℝ)^(n/20) := by
  apply block_growth hn <;> norm_num

private lemma block_fifty_six (hn : 3000 ≤ n) :
    (n:ℝ)^56 ≤ (256:ℝ)^(n/20) := by
  apply block_growth hn <;> norm_num

private lemma climb (n r t : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : C*((r+t:ℕ):ℝ) ≤ (n:ℝ)-((r+t:ℕ):ℝ)) :
    C^t * n.choose r ≤ (n.choose (r+t):ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have g : C*((r+t:ℕ):ℝ) ≤ (n:ℝ)-((r+t:ℕ):ℝ) := by
      push_cast at *
      linarith only [hc,h]
    have e : C*((r+t+1:ℕ):ℝ) ≤ ((n-(r+t):ℕ):ℝ) := by
      have l : r+t+1 ≤ n := by
        have q := le_trans (show 0 ≤ C*((r+(t+1):ℕ):ℝ) by positivity) h
        have b := sub_nonneg.mp q
        exact_mod_cast b
      rw [Nat.cast_sub (by omega)]
      push_cast at h ⊢
      linarith only [h]
    rw [pow_succ',mul_assoc]
    apply (mul_le_mul_of_nonneg_left (ih g) hc).trans
    have p : (0:ℝ) < ((r+t+1:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_right _ p
    rw [show r+(t+1) = r+t+1 by omega]
    have a : (n.choose (r+t+1):ℝ) * ((r+t+1:ℕ):ℝ) =
        n.choose (r+t) * ((n-(r+t):ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n (r+t)
    rw [a,mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left e (by positivity)

namespace FarZone

lemma n_pos (h : FarZone n u) : (0:ℝ) < n := Nat.cast_pos.mpr (by have := h.dim;omega)

lemma small_rank (h : FarZone n u) (hr : r ≤ u/2) :
    rankRatio n r ≤ 1/(n:ℝ)^21 := by
  let t := n/20
  have high := h.high
  have lt := h.lt
  have a : 3*(r+t) ≤ n := by dsimp [t];omega
  have b : 13*(r+t+t) ≤ 5*n := by dsimp [t];omega
  have a' : 3*((r+t:ℕ):ℝ) ≤ n := by exact_mod_cast a
  have b' : 13*((r+t+t:ℕ):ℝ) ≤ 5*(n:ℝ) := by exact_mod_cast b
  have c := climb n r t (C:=2) (by norm_num) (by linarith only [a'])
  have d := climb n (r+t) t (C:=8/5) (by norm_num) (by linarith only [b'])
  have p := h.n_pos
  rw [rankRatio,div_le_div_iff₀ (Nat.cast_pos.mpr (width_pos n)) (by positivity),one_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_right (block_twenty_one h.dim) (Nat.cast_nonneg _)).trans
  rw [show (16/5:ℝ) = 8/5*2 by norm_num,mul_pow,mul_assoc]
  apply (mul_le_mul_of_nonneg_left c (by positivity)).trans
  exact d.trans (by exact_mod_cast Nat.choose_le_middle (r+t+t) n)

lemma small_rank_sum (h : FarZone n u) :
    ∑ r ∈ range (u/2+1), rankRatio n r ≤ 1/(n:ℝ)^20 := by
  have p := h.n_pos
  have c := sum_le_card_nsmul (range (u/2+1)) (rankRatio n) (1/(n:ℝ)^21)
    (fun _ hr => h.small_rank (Nat.le_of_lt_succ (mem_range.mp hr)))
  apply c.trans
  rw [nsmul_eq_mul,card_range]
  have e : ((u/2+1:ℕ):ℝ) ≤ n := by exact_mod_cast (by have := h.lt;omega : u/2+1 ≤ n)
  apply (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq
  field_simp
  ring

private lemma small_tail_count (h : FarZone n u) (hr : r ≤ u)
    (hk : u < u+1-r+i+15) : tail n u r i ≤ 2^(n-(u+1)) * n^15 := by
  let k := u+1-r+i
  have a := tail_diagonal h.lt (k:=k) (t:=14) (by dsimp [k];omega)
  have b := single_le_sum (s:=range (u+1)) (f:=fun t => tail n u t (k-(u+1-t)))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hr))
  dsimp only at b
  rw [show k-(u+1-r)=i by dsimp [k];omega] at b
  apply (b.trans a).trans
  apply Nat.mul_le_mul_left
  have hn := h.dim
  have hu := h.lt
  have f (j) (hj : j ∈ range 15) : (u+1).choose j ≤ n^14 := by
    rw [mem_range] at hj
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hu j).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  apply (sum_le_card_nsmul _ _ _ f).trans
  rw [smul_eq_mul,card_range,show n^15=n*n^14 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem small_tail (h : FarZone n u) (hr : r ≤ u) (hk : u < u+1-r+i+15) :
    rankRatio n r * tailRatio n u r i ≤ 1/(n:ℝ)^40 := by
  have np := h.n_pos
  have hn := h.dim
  have hu := h.lt
  have hp : (0:ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (hr.trans hu.le))
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (width_pos _)
  have a : (n:ℝ)^56 ≤ (2:ℝ)^u := by
    apply (block_fifty_six h.dim).trans
    rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by have := h.low;omega)
  have b : (tail n u r i:ℝ) ≤ (2:ℝ)^(n-(u+1)) * (n:ℝ)^15 := by
    exact_mod_cast h.small_tail_count hr hk
  have c : √(n:ℝ) ≤ (n:ℝ) := by
    have q : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [sqrt_le_iff]
    exact ⟨np.le,by nlinarith⟩
  have e : rankRatio n r * tailRatio n u r i = (tail n u r i:ℝ) / W n := by
    unfold rankRatio tailRatio
    field_simp
    ring
  rw [e,div_le_div_iff₀ wp (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (show 0 < 2*√(n:ℝ) by positivity)
  calc
    _ ≤ ((2:ℝ)^(n-(u+1))*n^15) * n^40 * (2*n) := by gcongr
    _ = (2:ℝ)^(n-(u+1)) * (2 * (n:ℝ)^56) := by ring
    _ ≤ (2:ℝ)^(n-(u+1)) * (2 * 2^u) := by gcongr
    _ = (2:ℝ)^n := by rw [← pow_succ',← pow_add,Nat.sub_add_cancel hu]
    _ ≤ _ := width_lower_simple (by omega)

end FarZone

end Furedi.ExactFlow
