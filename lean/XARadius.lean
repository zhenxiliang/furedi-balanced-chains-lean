import XAMetric

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

open FiniteTable Real
namespace Tiny
variable {x y : Cube n} {D d : ℕ}

variable {Y : Ω → Cube n → Prop} {z : Cube n → ℝ} {S : Finset (Cube n)} {p : ℝ}

def safePair (z : Cube n → ℝ) (x y : Cube n) (r i : ℕ) : Prop :=
  avg (testA r i x y) z - avg (testB r i x y) z ≤
    root n (testA r i x y).card / (units:ℝ) + root n (testB r i x y).card / (units:ℝ)

def sensitive (u : ℕ) (z : Cube n → ℝ) (x y : Cube n) : Prop :=
  ∀ r ≤ u, ∀ i < r, safePair z x y r i

def rad (n D : ℕ) := √((n:ℝ)/(2*D))

def risk (n : ℕ) := exp (-(n:ℝ))

lemma loss (d : ℕ) (p : 0<d) :
    -2*(d:ℝ)*rad n d ^ 2 = -(n:ℝ) := by
  have t : (0:ℝ) < d := Nat.cast_pos.mpr p
  rw [rad,sq_sqrt (by positivity)]
  field_simp
  ring

lemma good_pair (c : Cylinder μ Y (lev n r) p) (e : (x,y) ∈ edges n u)
    (hm : u+1≤n/2) (hr : r ≤ u) (hi : i<r) :
    Budget μ (fun o => safePair (values Y o) x y r i) (2*risk n) := by
  obtain ⟨a,b⟩ := test_nonempty e (show i < min r (n-(u+1)) by omega) hr
  have x₁ := c.average_up (testA_subset r i x y) a
    (show 0≤rad n (testA r i x y).card from sqrt_nonneg _)
  have x₂ := c.average_down (testB_subset r i x y) b
    (show 0≤rad n (testB r i x y).card from sqrt_nonneg _)
  rw [loss _ (card_pos.mpr a)] at x₁
  rw [loss _ (card_pos.mpr b)] at x₂
  rw [two_mul]
  refine le_trans (μ.prob_le ?_) ((μ.prob_union _ _).trans (add_le_add x₁ x₂))
  intro o h
  by_contra! bad
  apply h
  unfold safePair
  have z₁ := root_cost n le_rfl (card_pos.mpr a)
  have z₂ := root_cost n le_rfl (card_pos.mpr b)
  change fraction Y (testA r i x y) o - fraction Y (testB r i x y) o ≤ _
  unfold rad at bad
  linarith only [z₁,z₂,bad.1,bad.2]

lemma regular (Y : Sample μ n) (e : (x,y)∈edges n u) (hm : u+1≤n/2) :
    Budget μ (fun o => sensitive u (Y.fn o) x y) ((n:ℝ)^2*(2*risk n)) := by
  let T := fun r i o => safePair (Y.fn o) x y r i
  have a (r) (h : r∈range (u+1)) :
      Budget μ (fun o => ∀ i∈range r, T r i o) (n*(2*risk n)) := by
    rw [mem_range] at h
    refine (repeated (s:=range r) (E:=T r) (x:=2*risk n)
      (fun i m => good_pair (Y.cyl r) e hm (by omega) (mem_range.mp m))).relax ?_
    rw [card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast show r≤n by omega)
      (by unfold risk;positivity)
  refine ((repeated (s:=range (u+1)) (E:=fun r o => ∀ i∈range r,T r i o) a).map ?_).relax ?_
  · intro o b r hr i hi
    exact b r (mem_range.mpr (by omega)) i (mem_range.mpr hi)
  rw [card_range,sq,mul_assoc (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast show u+1≤n by omega)
    (by unfold risk;positivity)

lemma failure_small (p : 53≤n) :
    (2:ℝ)^n*n*(5*n^2*risk n) ≤ 1/2 := by
  have t := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg n)
  have b := inductive_exp (k:=3) (c:=1/10) (t:=305/1000) (by decide : 0<53)
    (by norm_num) (by refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_step 16 _) (by norm_num));norm_num) p
  have w : (n:ℝ)^3 * ((2:ℝ)^n*risk n) ≤ 1/10 := by
    rw [show (2:ℝ)^n= exp (n*log 2) by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)],
      risk,←exp_add,←le_div_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg]
    exact b.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [t])) (by norm_num))
  linarith only [w]

end Tiny

end
end Furedi.Outer
