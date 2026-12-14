import XARadius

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

def bill (n u : ℕ) := ((n.choose u):ℝ)*units

lemma bill_pos (hu : u<n) : 0 < bill n u := by
  have t := Nat.choose_pos hu.le
  unfold bill units
  positivity

def pay (u : ℕ) (z : Cube n → ℝ) (x y : Cube n) (r i : ℕ) :=
  (tail n u r i:ℝ)/n.choose u * (avg (testA r i x y) z - avg (testB r i x y) z)

lemma cost_one (hu : u+1≤n/2) (he : (x,y)∈edges n u) (good : sensitive u z x y)
    (hr : r≤u) (hi : i<r) :
    pay u z x y r i ≤ piece n u r i / bill n u := by
  have c := testA_card he (show i<min r (n-(u+1)) by omega) hr
  have b := testB_card he (show i<min r (n-(u+1)) by omega) hr
  have t := compressed (show u<n by omega) hr hi
  have a : (0:ℝ) ≤ (tail n u r i:ℝ) / n.choose u := by positivity
  unfold pay
  refine (mul_le_mul_of_nonneg_left (good r hr i hi) a).trans ?_
  rw [←add_div,div_mul_div_comm,c,b]
  simp only [piece,bill,chooseFast_eq,Nat.cast_mul,Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by unfold units;positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (by positivity)

lemma charge (hu : u+1≤n/2) :
    correction u (n.choose u) z x y =
      ∑ r∈range (u+1),∑ i∈range r, pay u z x y r i := by
  unfold correction
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [min_eq_left (show r≤n-(u+1) by omega)]
  rfl

lemma vanishes (hr : ∀ a : Cube n,a.card=r → z a=0) :
    pay u z x y r i=0 := by
  rw [pay,avg_zero (testA_subset _ _ _ _) hr,avg_zero (testB_subset _ _ _ _) hr,
    sub_self,mul_zero]

lemma cost_below (hu : u+1≤n/2) (he : (x,y)∈edges n u) (good : sensitive u z x y)
    (skip : ∀ a : Cube n,a.card=u → z a=0) :
    correction u (n.choose u) z x y ≤ (normal n u:ℝ)/bill n u := by
  rw [charge hu,sum_range_succ,sum_eq_zero (fun i _ => vanishes skip),add_zero,cap_sum]
  push_cast
  rw [Finset.sum_div]
  apply sum_le_sum
  intro r hr
  rw [mem_range] at hr
  rw [Finset.sum_div]
  exact sum_le_sum (fun _ hi => cost_one hu he good hr.le (mem_range.mp hi))

lemma key_edge (hu : u+1≤n/2) (z₁ : ∀ a, 0≤z a ∧ z a≤1)
    (ab : 9/100≤avg (testB u 0 x y) z) : pay u z x y u 0 ≤ 91/100 := by
  have t : (tail n u u 0:ℝ) / n.choose u ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (tail_le_choose (by omega) _ _)) (Nat.cast_nonneg _)
  have c : avg (testA u 0 x y) z - avg (testB u 0 x y) z ≤ 91/100 := by
    linarith only [ab,(avg_unit z₁ (testA u 0 x y)).2]
  exact (mul_le_mul_of_nonneg_left c
    (show 0≤(tail n u u 0:ℝ) / n.choose u by positivity)).trans
      (mul_le_of_le_one_left (by norm_num) t)

lemma cost_only (hu : u+1≤n/2) (he : (x,y)∈edges n u) (good : sensitive u z x y)
    (skip : ∀ a : Cube n,a.card<u → z a=0) (z₁ : ∀ a, 0≤z a ∧ z a≤1)
    (ab : 9/100≤avg (testB u 0 x y) z) :
    correction u (n.choose u) z x y ≤ (topSum n u:ℝ)/bill n u + 91/100 := by
  rw [charge hu,sum_range_succ,sum_eq_zero (fun r m => sum_eq_zero (fun i _ =>
    vanishes (z:=z) (r:=r) (fun a ha => skip a (ha ▸ mem_range.mp m)))),zero_add,
    topSum,poly_one,Nat.cast_sum,Finset.sum_div]
  let f (i : ℕ) := if i=0 then (91:ℝ)/100 else 0
  have t : (∑ i∈range u,f i) ≤ 91/100 := by
    rw [show f = (fun i => if i=0 then (91:ℝ)/100 else 0) from rfl,sum_ite_eq']
    split <;> norm_num
  refine le_trans ?_ (add_le_add le_rfl t)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i v
  by_cases h : i=0
  · subst i; simpa [f] using key_edge hu z₁ ab (x:=x)
  simp only [if_neg h,f,add_zero]
  exact cost_one hu he good le_rfl (mem_range.mp v)

end Tiny

end
end Furedi.Outer
