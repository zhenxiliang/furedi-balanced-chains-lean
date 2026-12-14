import NCBudget
import EXCard

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
variable {z w : Cube n} {Y : Ω → Cube n → Prop} {d : ℕ → ℝ}

omit [Fintype Ω] in
def values (Z : Ω → α → Prop) (ω : Ω) (i : α) := indicator (Z ω i)

omit [Fintype Ω] in
lemma unit_values (Z : Ω → α → Prop) (ω : Ω) (i : α) :
    0 ≤ values Z ω i ∧ values Z ω i ≤ 1 := by
  unfold values indicator
  split <;> norm_num

lemma test_nonempty (he : (z,w)∈edges n u) (hi : i < min r (n-(u+1))) (hr : r ≤ u) :
    (testA r i z w).Nonempty ∧ (testB r i z w).Nonempty := by
  rw [←card_pos,←card_pos,testA_card he hi hr,testB_card he hi hr]
  have a := Nat.choose_pos (show u+1-r+i≤u by omega)
  constructor <;> exact Nat.mul_pos a (Nat.choose_pos (by omega))

lemma radius_sq (hn : 0<n) (ne : T.Nonempty) :
    -2*T.card*(shadowRad n T.card)^2 = -(82*(n:ℝ)/100) := by
  have c := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  rw [shadowRad,Real.sq_sqrt (by positivity)]
  field_simp
  ring

def baseCost (n : ℕ) := exp (-(82*(n:ℝ)/100))
def rareCost (n : ℕ) := exp (-(76*(n:ℝ)/100))
def farCost (n : ℕ) := exp (-(85*(n:ℝ)/100))

lemma regular (hn : 0<n) (h : Cylinder μ Y (lev n r) p) (he : (z,w)∈edges n u)
    (hi : i < min r (n-(u+1))) (hr : r ≤ u) :
    Budget μ (fun o =>
      avg (testA r i z w) (values Y o) ≤ p + shadowRad n (testA r i z w).card ∧
      p - shadowRad n (testB r i z w).card ≤ avg (testB r i z w) (values Y o))
      (2*baseCost n) := by
  obtain ⟨a,b⟩ := test_nonempty he hi hr
  rw [two_mul]
  refine Budget.pair ?_ ?_
  · have v := h.average_up (testA_subset r i z w) a (show 0≤shadowRad n (testA r i z w).card from
      Real.sqrt_nonneg _)
    rw [radius_sq hn a] at v
    exact le_trans (μ.prob_le fun o m => (lt_of_not_ge m).le) v
  have v := h.average_down (testB_subset r i z w) b (show 0≤shadowRad n (testB r i z w).card from
    Real.sqrt_nonneg _)
  rw [radius_sq hn b] at v
  exact le_trans (μ.prob_le fun o m => (lt_of_not_ge m).le) v

lemma exceptional (h : ShadowZone n u) (c : Cylinder μ Y (lev n u) p)
    (he : (z,w)∈edges n u) :
    Budget μ (fun o => avg (testA u 0 z w) (values Y o) -
      avg (testB u 0 z w) (values Y o) ≤ 95/100) (rareCost n) := by
  have h0 := h.dim
  have h1 := h.low
  have h2 := h.mid
  have ir : 0 < min u (n-(u+1)) := by omega
  have v := c.rare (testA_subset u 0 z w) (testB_subset u 0 z w)
    (show 0<n by omega)
  refine le_trans (μ.prob_le fun o m => lt_of_not_ge m) (v ?_ ?_)
  · simpa only [testA_card he ir le_rfl,show u+1-u+0=1 by omega,Nat.choose_one_right,
      Nat.choose_zero_right, mul_one] using h1
  rw [testB_card he ir le_rfl,show u+1-u+0=1 by omega,Nat.choose_one_right,
    Nat.zero_add,Nat.choose_one_right]
  have e : 121≤2*(n-(u+1)) := by omega
  nlinarith only [Nat.mul_le_mul h1 e]

end
end Furedi.Concentration
