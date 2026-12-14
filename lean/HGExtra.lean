import HGMain

/-! Remaining labels, and the prefix selected for the supplemental switches. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def auxCount (n q h X : ℕ) (long : Bool) (t : ℕ) :=
  if t < h then demand n q t - mainUse n q h X long t else 0

def takeFrom (f : ℕ → ℕ) (p t : ℕ) := min (f t) (p - ∑ i ∈ range t, f i)

def inPairs (n q h X : ℕ) (long : Bool) :=
  takeFrom (auxCount n q h X long) (2 * extraPairs n q X)

def singles (n q h X : ℕ) (long : Bool) (t : ℕ) :=
  auxCount n q h X long t - inPairs n q h X long t

def twins (n q h X : ℕ) (long : Bool) (t : ℕ) := inPairs n q h X long t / 2
def odds (n q h X : ℕ) (long : Bool) (t : ℕ) := inPairs n q h X long t % 2

def crossPairs (n q h X : ℕ) (long : Bool) :=
  (∑ t ∈ range h, odds n q h X long t)/2

lemma takeFrom_sum (f : ℕ → ℕ) (p k : ℕ) :
    ∑ t ∈ range k, takeFrom f p t = min (∑ t ∈ range k, f t) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,ih,takeFrom]
    omega

lemma inPairs_le (n q h X : ℕ) (long : Bool) (t : ℕ) :
    inPairs n q h X long t ≤ auxCount n q h X long t := min_le_left _ _

lemma switches_and_fixed (n q h X : ℕ) (long : Bool) (t : ℕ) :
    singles n q h X long t + 2*twins n q h X long t + odds n q h X long t =
      auxCount n q h X long t := by
  have := inPairs_le n q h X long t
  unfold singles twins odds
  omega

lemma cross_bound (n q h X : ℕ) (long : Bool) : crossPairs n q h X long ≤ h/2 := by
  unfold crossPairs
  apply Nat.div_le_div_right
  have e := sum_le_card_nsmul (range h) (odds n q h X long) 1
    (fun i _ => by unfold odds;omega)
  simpa using e

namespace Base
variable (D : Base n m q h X long)
include D

lemma main_bound (ht : t<h) : mainUse n q h X long t ≤ demand n q t := by
  have f : firstPairs n q X ≤ firstCount n q := min_le_right _ _
  have a := D.first
  have b := D.gap_eq
  have c := D.pay
  rcases Nat.eq_zero_or_pos t with rfl|t0
  · rw [mainUse,D.picked_zero (by omega),demand]
    simp only [if_true,if_false,Nat.zero_ne_one,add_zero]
    omega
  by_cases e : t = 1
  · subst t
    rw [mainUse,D.picked_zero le_rfl,demand,initialOnes,show q+1+1=q+2 by omega]
    split_ifs <;> omega
  rw [mainUse,if_neg t0.ne',if_neg e,zero_add,zero_add,demand,if_neg t0.ne',D.picked_formula ht]
  exact min_le_left _ _

lemma surplus_zero : auxCount n q h X long 0 = gapCount n q - firstPairs n q X := by
  rw [auxCount,if_pos D.params.depth,demand,mainUse,D.picked_zero (by norm_num)]
  simp only [if_true,Nat.zero_ne_one,if_false,add_zero]
  have := D.gap_eq
  omega

lemma surplus_formula (t0 : 0<t) (ht : t<h) :
    auxCount n q h X long t =
      min (n.choose (q+t+1) - n.choose (q+t))
        (W n - n.choose (q+t) - n.choose (q-1)) -
      if t=1 then initialOnes n q X long else 0 := by
  have a : n.choose (q+t) ≤ n.choose (q+t+1) :=
    Nat.choose_le_succ_of_lt_half_left (by have := D.mid;omega)
  rw [auxCount,if_pos ht,demand,if_neg t0.ne',mainUse,if_neg t0.ne',D.picked_formula ht]
  omega

lemma use_total :
    ∑ t ∈ range h, mainUse n q h X long t =
      n.choose q + firstPairs n q X + initialOnes n q X long + n.choose (q-1) := by
  have hh := D.height
  simp only [mainUse,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega : 0<h)),
    if_pos (mem_range.mpr (by omega : 1<h)),D.picked_total]

lemma surplus_plus (ht : t < h) :
    mainUse n q h X long t + auxCount n q h X long t = demand n q t := by
  rw [auxCount,if_pos ht,Nat.add_sub_of_le (D.main_bound ht)]

lemma surplus_total :
    (∑ t ∈ range h, auxCount n q h X long t) +
      (n.choose q + firstPairs n q X + initialOnes n q X long + n.choose (q-1)) = W n := by
  rw [← D.use_total,add_comm,← sum_add_distrib,
    sum_congr rfl (fun _ ht => D.surplus_plus (mem_range.mp ht)),
    type_total D.params.depth D.mid.le,D.width_eq]

lemma pair_room : 2*extraPairs n q X ≤ ∑ t ∈ range h, auxCount n q h X long t := by
  have a := D.surplus_total
  have b := D.first_eq
  have c := D.rem
  unfold initialOnes firstPairs exchange at a
  unfold extraPairs exchange
  split_ifs at a <;> omega

lemma selected_total :
    ∑ t ∈ range h, inPairs n q h X long t = 2*extraPairs n q X := by
  rw [inPairs,takeFrom_sum,min_eq_right D.pair_room]

lemma selected_split :
    2*(∑ t ∈ range h, twins n q h X long t) +
      (∑ t ∈ range h, odds n q h X long t) = 2*extraPairs n q X := by
  rw [← D.selected_total,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  unfold twins odds
  omega

lemma cross_even : 2*crossPairs n q h X long = ∑ t ∈ range h, odds n q h X long t := by
  have := D.selected_split
  unfold crossPairs
  omega

lemma pairs_used :
    (∑ t ∈ range h, twins n q h X long t) + crossPairs n q h X long = extraPairs n q X := by
  have := D.selected_split
  have := D.cross_even
  omega

end Base

end Furedi.Outer.Design
