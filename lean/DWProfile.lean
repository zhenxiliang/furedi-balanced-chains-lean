import RWRatios
import DWEval

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

variable {a b l u : ℕ}
namespace Base
variable (D : Base n m q h X long)
include D

lemma pair_cumulative (r : ℕ) :
    pairBefore n q h X r ≤ mainBefore n q h r := by
  rw [←D.pair_sum,←D.picked_sum]
  exact sum_le_sum (fun t _ => D.pair_le t)

lemma ordered_share (e : i ≤ j) :
    (mainBefore n q h i:ℤ)-pairBefore n q h X i ≤
    (mainBefore n q h j:ℤ)-pairBefore n q h X j := by
  have a := D.pair_cumulative i
  have b := D.pair_cumulative j
  have k : mainBefore n q h i - pairBefore n q h X i ≤
      mainBefore n q h j - pairBefore n q h X j := by
    rw [←D.fixed_sum,←D.fixed_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun _ _ _ => Nat.zero_le _)
  omega

lemma coarse (hi : 0 < i) :
    (trailing n q i:ℤ)+mainBefore n q h (i-1) - n.choose (q-1) ≤ psi n q h X long i ∧
    psi n q h X long i ≤ (trailing n q i:ℤ)+mainBefore n q h (i+1) - n.choose (q-1) := by
  have l : long.toNat ≤ 1 := by cases long <;> decide
  have b := D.ordered_share (show i-1 ≤ i+1-2*long.toNat by omega)
  have c := D.ordered_share (show i+1-2*long.toNat ≤ i+1 by omega)
  have v := D.pair_mono (show i-1 ≤ i by omega)
  have w := D.pair_mono (show i ≤ i+1 by omega)
  rw [D.psi_formula hi]
  omega

lemma base_ratio (i : ℕ) :
    ((mainBefore n q h i:ℝ) - n.choose (q-1)) / W n =
      max (-ratioAt n m (h+1)) (ratioAt n m (h-i) - 1) := by
  have x := D.params.cut
  have w : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have v : q+min i h = m-(h-i) := by omega
  unfold mainBefore ratioAt layerSize
  rw [v,show m-(h+1)=q-1 by omega,←neg_div,
    show (1:ℝ)=(W n:ℝ)/W n from (div_self w.ne').symm,←sub_div]
  rcases le_total (W n) (n.choose (q-1)+n.choose (m-(h-i))) with l|l
  · have e := Nat.cast_le (α:=ℝ) |>.mpr l
    rw [Nat.cast_add] at e
    rw [Nat.cast_sub l,Nat.cast_add,max_eq_right
      ((div_le_div_iff_of_pos_right w).mpr (by linarith only [e]))]
    ring
  have e := Nat.cast_le (α:=ℝ) |>.mpr l
  rw [Nat.cast_add] at e
  rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_sub,
    max_eq_left ((div_le_div_iff_of_pos_right w).mpr (by linarith only [e]))]

lemma profile (hi : 0 < i) (u : i≤q) :
    ratioAt n m (h+i) + max (-ratioAt n m (h+1)) (ratioAt n m (h-(i-1))-1) ≤
      psiRatio n q h X long i ∧
    psiRatio n q h X long i ≤
      ratioAt n m (h+i) + max (-ratioAt n m (h+1)) (ratioAt n m (h-(i+1))-1) := by
  have cut := D.params.cut
  have t : ratioAt n m (h+i) = (trailing n q i:ℝ) / W n := by
    rw [ratioAt,layerSize,trailing,if_pos u,show m-(h+i)=q-i by omega]
  rw [t,←D.base_ratio,←D.base_ratio,psiRatio,←add_div,←add_div]
  obtain ⟨a,b⟩ := D.coarse hi
  have c : (trailing n q i:ℝ)+mainBefore n q h (i-1) - n.choose (q-1) ≤ (psi n q h X long i:ℝ) :=
    by exact_mod_cast a
  have d : (psi n q h X long i:ℝ) ≤ (trailing n q i:ℝ)+mainBefore n q h (i+1) - n.choose (q-1) :=
    by exact_mod_cast b
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (width_pos _)),
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (width_pos _))]
  constructor
  · linarith only [c]
  linarith only [d]

end Base

end
end Furedi.Outer.Design
