import EXTests
import Mathlib.Data.Nat.Choose.Central

/-!
# Explicit central and near-central rank bounds

The main estimate is 2^n ≤ 8 √n binom(n,u) throughout the shadow zone.
The central estimate is proved by squaring the elementary recurrence.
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

lemma width_pos (n : ℕ) : 0 < W n := Nat.choose_pos (Nat.div_le_self n 2)

private lemma even_sq (t : ℕ) (ht : 1 ≤ t) :
    ((2:ℝ)^(2*t))^2 ≤ (t.centralBinom:ℝ)^2 * (4*t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [Nat.centralBinom,Nat.choose]
  | succ t _ ih =>
    have e : ((t:ℝ)+1) * (t+1).centralBinom =
        2 * (2*(t:ℝ)+1) * t.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ t
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+1 by positivity)
    rw [show 2*(t+1) = 2*t+2 by omega,pow_add]
    push_cast
    calc
      _ = 16 * (t+1:ℝ) * ((2:ℝ)^(2*t))^2 := by ring
      _ ≤ 16 * (t+1:ℝ) * ((t.centralBinom:ℝ)^2 * (4*t)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 4 * (2 * (2*(t:ℝ)+1) * t.centralBinom)^2 := by
        nlinarith only [sq_nonneg (t.centralBinom:ℝ)]
      _ = _ := by rw [← e]; ring

private lemma odd_double (t : ℕ) : (t+1).centralBinom = W (2*t+1)*2 := by
  have e := Nat.choose_symm (show t ≤ 2*t+1 by omega)
  rw [show 2*t+1-t = t+1 by omega] at e
  rw [Nat.centralBinom,show 2*(t+1) = 2*t+1+1 by omega,Nat.choose_succ_succ,
    e,W,show (2*t+1)/2 = t by omega,mul_two]

theorem width_sq (n : ℕ) : ((2:ℝ)^n)^2 ≤ (W n:ℝ)^2 * (2*(n+1:ℝ)) := by
  by_cases z : n = 0
  · norm_num [z,W]
  obtain ⟨t,ht⟩ : ∃ t, n = 2*t ∨ n = 2*t+1 := ⟨n/2,by omega⟩
  rcases ht with rfl|rfl
  · apply (even_sq t (by omega)).trans
    have e : W (2*t) = t.centralBinom := by
      rw [W,Nat.centralBinom,show 2*t/2 = t by omega]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    push_cast
    linarith
  · have h := even_sq (t+1) (by omega)
    rw [odd_double,show 2*(t+1) = 2*t+1+1 by omega,pow_succ (2:ℝ) (2*t+1)] at h
    push_cast at h ⊢
    linarith only [h]

theorem width_lower (n : ℕ) : (2:ℝ)^n ≤ (W n:ℝ) * √(2*(n+1:ℝ)) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  exact width_sq n

theorem width_lower_simple (hn : 1 ≤ n) : (2:ℝ)^n ≤ (W n:ℝ) * (2*√(n:ℝ)) := by
  apply (width_lower n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,by linarith⟩

private lemma ratio_step (hj : u ≤ j) (hc : n-j ≤ j+1 + 2*t) :
    (n.choose (j+1):ℝ) ≤ n.choose j * exp (2*(t:ℝ)/(u+1)) := by
  have e : (n.choose (j+1):ℝ) * (j+1:ℝ) = n.choose j * ((n-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have a : ((n-j:ℕ):ℝ) ≤ (j+1:ℝ) + 2*t := by exact_mod_cast hc
  have b : (u+1:ℝ) ≤ j+1 := by exact_mod_cast Nat.succ_le_succ hj
  apply le_of_mul_le_mul_right _ (show 0 < (j+1:ℝ) by positivity)
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  rw [add_mul,one_mul]
  apply a.trans
  rw [add_comm]
  apply add_le_add_right
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

lemma width_ratio_exp (n u t : ℕ) (ht : u+t ≤ n/2) :
    (W n:ℝ) ≤ n.choose (n/2-t) * exp ((t:ℝ)*(t+1)/(u+1)) := by
  induction t with
  | zero => simp [W]
  | succ t ih =>
    let j := n/2-(t+1)
    have h := ratio_step (n:=n) (j:=j) (t:=t+1) (u:=u)
      (by dsimp [j];omega) (by dsimp [j];omega)
    have p := ih (by omega)
    rw [show n/2-t = j+1 by dsimp [j];omega] at p
    apply p.trans
    apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    rw [mul_assoc,← exp_add]
    push_cast
    apply le_of_eq
    congr 2
    ring

lemma exp_thirteen_tenths : exp (13/10) ≤ 4 := by
  rw [show (13/10:ℝ) = ((16:ℕ):ℝ) * (13/160) by norm_num,exp_nat_mul]
  apply (pow_le_pow_left₀ (exp_pos _).le
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 16).trans
  norm_num

namespace ShadowZone

lemma lt (h : ShadowZone n u) : u < n := by have := h.mid; omega
lemma u_min (h : ShadowZone n u) : 53 ≤ u := by have := h.low; have := h.dim; omega
lemma v_min (h : ShadowZone n u) : 61 ≤ n-(u+1) := by have := h.dim; have := h.mid; omega
lemma le_v (h : ShadowZone n u) : u+1 ≤ n-(u+1) := by have := h.mid; omega
lemma n_le (h : ShadowZone n u) : 43*(n:ℝ) ≤ 100*u := by exact_mod_cast h.low

lemma exponent (h : ShadowZone n u) :
    ((n/2-u:ℕ):ℝ)*(((n/2-u:ℕ):ℝ)+1)/(u+1) ≤ 13/10 := by
  have a : (121:ℝ) ≤ n := by exact_mod_cast h.dim
  have b : 11 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [a])
  have c := sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have d : 11*√(n:ℝ) ≤ n := by
    nlinarith only [c,mul_le_mul_of_nonneg_right b (sqrt_nonneg (n:ℝ))]
  rw [div_le_iff₀ (by positivity)]
  have g := mul_le_mul h.near (add_le_add_right h.near 1) (by positivity) (by positivity)
  apply g.trans
  nlinarith only [c,d,h.n_le]

theorem ratio (h : ShadowZone n u) : (W n:ℝ) ≤ n.choose u * (4:ℝ) := by
  have a := h.mid
  have b := width_ratio_exp n u (n/2-u) (by omega)
  rw [show n/2-(n/2-u)=u by omega] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr h.exponent).trans exp_thirteen_tenths) (by positivity))

theorem volume (h : ShadowZone n u) : (2:ℝ)^n ≤ 8 * √(n:ℝ) * n.choose u := by
  have hn := h.dim
  apply (width_lower_simple (n:=n) (by omega)).trans
  exact (mul_le_mul_of_nonneg_right h.ratio (by positivity)).trans_eq (by ring)

end ShadowZone

end Furedi.ExactFlow
