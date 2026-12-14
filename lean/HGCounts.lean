import HGBasic

/-!
# Exact integer apportionment of the main positive types

The operation of taking the highest part of the demand is expressed
by clamping its cumulative count. Apportioning switches by floors of
the cumulative counts preserves every integer total.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

lemma prefix_diff (f : ℕ → ℕ) (mono : Monotone f) (z : f 0 = 0) (k : ℕ) :
    (∑ i ∈ range k, (f (i+1) - f i)) = f k := by
  induction k with
  | zero => simp [z]
  | succ k ih =>
    rw [sum_range_succ,ih]
    exact Nat.add_sub_of_le (mono (Nat.le_succ _))

lemma floor_share {a b z N : ℕ} (ha : a ≤ b) (hz : z ≤ N) (hp : 0 < N) :
    b*z/N - a*z/N ≤ b-a := by
  have e : b*z ≤ a*z + (b-a)*N := by
    have g := Nat.mul_le_mul_left (b-a) hz
    have s : a*z+(b-a)*z = b*z := by rw [← add_mul,Nat.add_sub_of_le ha]
    omega
  have v : b*z/N ≤ (a*z+(b-a)*N)/N := Nat.div_le_div_right e
  rw [Nat.add_mul_div_right _ _ hp] at v
  omega

namespace Base
variable (D : Base n m q h X long)
include D

lemma mid : q+h = n/2 := by have := D.params.odd; have := D.params.cut;omega
lemma q_min : 5 ≤ q := by have := D.params.dim; have := D.params.low;omega
lemma q_mid : q ≤ n/2 := by have := D.mid;omega
lemma width_eq : n.choose (q+h) = W n := by rw [D.mid,W]
lemma pool_pos : 0 < n.choose (q-1) := Nat.choose_pos (by have := D.q_mid;omega)
lemma pool_le : n.choose (q-1) ≤ n.choose q := Route.choose_left (Nat.sub_le _ _) D.q_mid
lemma first_eq : firstCount n q + n.choose (q-1) = n.choose q := Nat.sub_add_cancel D.pool_le

lemma step : n.choose q ≤ n.choose (q+1) := by
  exact Nat.choose_le_succ_of_lt_half_left (by have := D.mid;have := D.height;omega)

lemma step₂ : n.choose (q+1) ≤ n.choose (q+2) := by
  exact Nat.choose_le_succ_of_lt_half_left (by have := D.mid;have := D.height;omega)

lemma gap_eq : gapCount n q + n.choose q = n.choose (q+1) := Nat.sub_add_cancel D.step

lemma enough : 2*n.choose q + gapCount n q ≤ W n := by
  have := D.pay
  have := D.first_eq
  have := D.gap_eq
  have := D.spare
  have := D.step₂
  omega

lemma rods_one : rods n q 1 = firstCount n q := by
  have := D.q_min
  rw [rods,if_pos (by omega),if_neg (by omega),Nat.add_sub_cancel,firstCount]

lemma before_mono : Monotone (mainBefore n q h) := by
  intro a b hab
  unfold mainBefore
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_left
  exact Route.choose_left (by omega) (by have := D.mid;omega)

lemma before_start : mainBefore n q h 2 = 0 := by
  have := D.height
  rw [mainBefore,min_eq_left (by omega),Nat.sub_eq_zero_of_le D.spare]

lemma before_zero {t : ℕ} (ht : t ≤ 2) : mainBefore n q h t = 0 :=
  Nat.eq_zero_of_le_zero ((D.before_mono ht).trans_eq D.before_start)

lemma before_end (ht : h ≤ t) : mainBefore n q h t = n.choose (q-1) := by
  rw [mainBefore,min_eq_right ht,D.width_eq,Nat.add_sub_cancel]

lemma picked_zero (ht : t ≤ 1) : picked n q h t = 0 := by
  rw [picked,D.before_zero (by omega),Nat.zero_sub]

lemma picked_end (ht : h ≤ t) : picked n q h t = 0 := by
  rw [picked,D.before_end (by omega),D.before_end ht,Nat.sub_self]

lemma picked_formula (ht : t < h) :
    picked n q h t = min (n.choose (q+t+1) - n.choose (q+t))
      (n.choose (q-1) + n.choose (q+t+1) - W n) := by
  have a : n.choose (q+t) ≤ n.choose (q+t+1) :=
    Nat.choose_le_succ_of_lt_half_left (by have := D.mid;omega)
  rw [picked,mainBefore,mainBefore,min_eq_left (by omega),min_eq_left ht.le,
    ← Nat.add_assoc]
  omega

lemma picked_sum (k : ℕ) : ∑ t ∈ range k, picked n q h t = mainBefore n q h k :=
  prefix_diff _ D.before_mono (D.before_zero (by omega)) k

lemma picked_total : ∑ t ∈ range h, picked n q h t = n.choose (q-1) :=
  (D.picked_sum h).trans (D.before_end le_rfl)

lemma pair_mono : Monotone (pairBefore n q h X) := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (D.before_mono hab))

lemma pair_zero : pairBefore n q h X 0 = 0 := by
  rw [pairBefore,D.before_zero (by norm_num),zero_mul,Nat.zero_div]

lemma pair_end (ht : h ≤ t) : pairBefore n q h X t = mixedPairs n q X := by
  rw [pairBefore,D.before_end ht,Nat.mul_div_cancel_left _ D.pool_pos]

lemma pair_le (t : ℕ) : pickedPairs n q h X t ≤ picked n q h t :=
  floor_share (D.before_mono (Nat.le_succ t)) (min_le_left _ _) D.pool_pos

lemma fixed_pair (t : ℕ) :
    pickedPairs n q h X t + pickedFixed n q h X t = picked n q h t :=
  Nat.add_sub_of_le (D.pair_le t)

lemma pair_sum (k : ℕ) : ∑ t ∈ range k, pickedPairs n q h X t = pairBefore n q h X k :=
  prefix_diff _ D.pair_mono D.pair_zero k

lemma fixed_sum (k : ℕ) :
    ∑ t ∈ range k, pickedFixed n q h X t = mainBefore n q h k - pairBefore n q h X k := by
  rw [← D.picked_sum,← D.pair_sum]
  conv_rhs => lhs; arg 2; intro t; rw [← D.fixed_pair t]
  rw [sum_add_distrib,Nat.add_sub_cancel_left]

lemma pair_total : ∑ t ∈ range h, pickedPairs n q h X t = mixedPairs n q X :=
  (D.pair_sum h).trans (D.pair_end le_rfl)

lemma fixed_total : ∑ t ∈ range h, pickedFixed n q h X t =
    n.choose (q-1) - mixedPairs n q X := by
  rw [D.fixed_sum,D.before_end le_rfl,D.pair_end le_rfl]

lemma pair_split :
    firstPairs n q X + mixedPairs n q X + extraPairs n q X = exchange n X := by
  have := D.first_eq
  unfold firstPairs mixedPairs extraPairs
  omega

lemma pairs_expected :
    exchange n X + (if long then 2^(n-1) else h*W n) =
      (if long then (h+1)*W n else 2^(n-1)) := by
  have s := D.split
  have t := D.mode
  have := D.rem
  unfold exchange
  cases long <;> simp only [if_true,Bool.false_eq_true,if_false,add_mul,one_mul] at t ⊢ <;> omega

end Base

end Furedi.Outer.Design
