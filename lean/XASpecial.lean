import XACost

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

lemma special_top (k : CardTest n m q) :
    (topSum n q:ℝ)/bill n q ≤ 9/100 := by
  have g := k.special
  simp only [special,chooseFast_eq,decide_eq_true_eq] at g
  have z : 100*(topSum n q:ℝ) ≤ 9*((n.choose q:ℝ)*units) := by exact_mod_cast g.2.2.2
  exact div_le_of_le_mul₀ (by unfold bill;positivity) (by norm_num)
    (by unfold bill;linarith only [z])

lemma regular_norm (k : CardTest n m q) (w : u ∈ Ico q m) :
    (normal n u:ℝ)/bill n u ≤ 1/2 := by
  have z : 2*(normal n u:ℝ) ≤ (n.choose u:ℝ)*units := by exact_mod_cast k.regular w
  exact div_le_of_le_mul₀ (by unfold bill;positivity) (by norm_num)
    (by unfold bill;linarith only [z])

def testRate (n u : ℕ) := ((n.choose (u+1) - n.choose u:ℕ):ℝ)/(n.choose u:ℝ)

lemma rate (k : CardTest n m q) (hu : q+1≤n/2) :
    9/100 ≤ testRate n q ∧
    n * (2 * testRate n q) ≤ (q * ((n-(q+1):ℕ):ℝ)) * (testRate n q - 9/100)^2 := by
  have v := k.special
  simp only [special,chooseFast_eq,decide_eq_true_eq] at v
  let r : ℕ := n.choose q
  let a : ℕ := n.choose (q+1)-r
  have g : (0:ℝ) < r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have d : 9*(r:ℝ) ≤ 100*a := by exact_mod_cast v.2.1
  have t : 20000*(n:ℝ)*a*r ≤ q*((n-(q+1):ℕ):ℝ)*(100*a-9*(r:ℝ))^2 := by
    have b : 20000*(n:ℝ)*a*r ≤ q*((n-(q+1):ℕ):ℝ)*((↑(100*a-9*r:ℕ):ℝ))^2 := by
      exact_mod_cast v.2.2.1
    rw [Nat.cast_sub (show 9*r≤100*a from v.2.1)] at b
    push_cast at b
    exact b
  change 9/100 ≤ (a:ℝ)/r ∧ n*(2*((a:ℝ)/r))≤q*((n-(q+1):ℕ):ℝ)*((a:ℝ)/r-9/100)^2
  constructor
  · rw [le_div_iff₀ g];linarith only [d]
  field_simp
  rw [div_le_div_iff₀ g (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right t g.le]

lemma guard (k : CardTest n m q) (hu : q+1≤n/2) (he : (x,y) ∈ edges n q)
    (c : Cylinder μ Y (lev n q) (testRate n q)) :
    Budget μ (fun o => 9/100 ≤ avg (testB q 0 x y) (values Y o)) (risk n) := by
  obtain ⟨v,t⟩ := rate k hu
  have hq : 0<q := by
    have u := k.special
    simp only [special,decide_eq_true_eq] at u
    exact u.1
  have ir : 0 < min q (n-(q+1)) := by omega
  have eq := testB_card he ir le_rfl
  rw [show q+1-q+0=1 by omega,Nat.choose_one_right,Nat.choose_one_right] at eq
  have g : (testB q 0 x y).Nonempty := card_pos.mp (by rw [eq];exact Nat.mul_pos hq (by omega))
  have b := c.bernstein_down (testB_subset _ _ _ _) g (sub_nonneg.mpr v) n
    (by rw [eq,Nat.cast_mul];exact t)
  rw [sub_sub_cancel] at b
  exact le_trans (μ.prob_le (fun o f => lt_of_not_ge f)) b

end Tiny

end
end Furedi.Outer
