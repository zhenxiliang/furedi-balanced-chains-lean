import HGSigns

/-!
# Pointwise and first-difference tests on the two main type shifts

A newly activated type can only improve the lower bound for the
first difference. Once a type is used, the next larger type is full.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {a b l : ℕ} {A : Book n m q h long M U} {Y : Reserve h}

def posType (n q t : ℕ) := n.choose (q+t+1) - n.choose (q+t)
def typeChange (n q t : ℕ) : ℝ := (posType n q (t+1):ℝ) - posType n q t
def pickChange (n q h t : ℕ) : ℝ := (picked n q h (t+1):ℝ) - picked n q h t

namespace Base
variable (D : Base n m q h X long)
include D

lemma picked_none (ht : t<h) (e : n.choose (q-1) + n.choose (q+t+1) ≤ W n) :
    picked n q h t = 0 := by
  rw [D.picked_formula ht,Nat.sub_eq_zero_of_le e,min_eq_right (Nat.zero_le _)]

lemma picked_full (ht : t<h) (e : W n ≤ n.choose (q-1) + n.choose (q+t)) :
    picked n q h t = posType n q t := by
  rw [D.picked_formula ht,posType]
  omega

lemma picked_le (t : ℕ) : picked n q h t ≤ posType n q t := by
  rcases lt_or_ge t h with ht|ht
  · rw [D.picked_formula ht]
    exact min_le_left _ _
  rw [D.picked_end ht]
  exact Nat.zero_le _

lemma picked_next (ht : t+1<h) (e : 0 < picked n q h t) :
    picked n q h (t+1) = posType n q (t+1) := by
  rw [D.picked_formula (by omega : t<h)] at e
  apply D.picked_full ht
  rw [← add_assoc q t]
  omega

lemma pick_change_lower (ht : t+1<h) :
    min 0 (typeChange n q t) ≤ pickChange n q h t := by
  unfold pickChange typeChange
  by_cases e : 0 < picked n q h t
  · rw [D.picked_next ht e]
    apply (min_le_right _ _).trans
    exact sub_le_sub_left (by exact_mod_cast D.picked_le t) _
  rw [Nat.eq_zero_of_not_pos e,Nat.cast_zero,sub_zero]
  exact (min_le_left _ _).trans (Nat.cast_nonneg _)

lemma changes (hi : 2 ≤ i) :
    targetMix n q h X long (i+1) - targetMix n q h X long i =
      blend (share n q X) (pickChange n q h (i-1)) (pickChange n q h (i-2*long.toNat)) := by
  have e : long.toNat ≤ 1 := by cases long <;> decide
  unfold targetMix blend pickChange
  rw [show i+1-1 = i-1+1 by omega,show i+1-2*long.toNat = i-2*long.toNat+1 by omega]
  ring

lemma change_lower (hi : 2 ≤ i) (hh : i < h/2) :
    min (min 0 (typeChange n q (i-1))) (min 0 (typeChange n q (i-2*long.toNat))) ≤
      targetMix n q h X long (i+1) - targetMix n q h X long i := by
  have t := D.height
  rw [D.changes hi]
  exact (min_le_min (D.pick_change_lower (by omega)) (D.pick_change_lower (by omega))).trans
    (blend_bounds D.share_bounds.1 D.share_bounds.2).1

lemma change_upper (hi : 2 ≤ i) :
    targetMix n q h X long (i+1) - targetMix n q h X long i ≤
      max (pickChange n q h (i-1)) (pickChange n q h (i-2*long.toNat)) := by
  rw [D.changes hi]
  exact (blend_bounds D.share_bounds.1 D.share_bounds.2).2

lemma nonactive (hi : 2 ≤ i) (h₁ : picked n q h (i-1) = 0)
    (h₂ : picked n q h (i-2*long.toNat) = 0) : D.book.targets i = 0 := by
  have a := D.fixed_pair (i-1)
  have b := D.fixed_pair (i-2*long.toNat)
  rw [D.targets,mainSize,if_neg (by omega)]
  omega

lemma positive_if (hi : 2 ≤ i)
    (h₁ : rods n q i+2 ≤ picked n q h (i-1))
    (h₂ : rods n q i+2 ≤ picked n q h (i-2*long.toNat)) :
    rods n q i < D.book.targets i := by
  apply D.mix_positive hi
  apply le_trans _ (blend_bounds D.share_bounds.1 D.share_bounds.2).1
  exact le_min (by exact_mod_cast h₁) (by exact_mod_cast h₂)

lemma negative_if (hi : 2 ≤ i)
    (h₁ : picked n q h (i-1)+2 ≤ rods n q i)
    (h₂ : picked n q h (i-2*long.toNat)+2 ≤ rods n q i) :
    D.book.targets i < rods n q i := by
  apply D.mix_negative hi
  have a : (picked n q h (i-1):ℝ) + 2 ≤ rods n q i := by exact_mod_cast h₁
  have b : (picked n q h (i-2*long.toNat):ℝ) + 2 ≤ rods n q i := by exact_mod_cast h₂
  exact (add_le_add_right (blend_bounds D.share_bounds.1 D.share_bounds.2).2 _).trans
    (by rw [← max_add_add_right];exact max_le a b)

lemma strict_rise (hi : 2 ≤ i) (hh : i < h/2)
    (h₁ : 4 ≤ min 0 (typeChange n q (i-1)) + ((rods n q i:ℝ) - rods n q (i+1)))
    (h₂ : 4 ≤ min 0 (typeChange n q (i-2*long.toNat)) + ((rods n q i:ℝ) - rods n q (i+1))) :
    D.book.targets i + rods n q (i+1) < D.book.targets (i+1) + rods n q i := by
  have c := D.change_lower hi hh
  rw [min_def] at c
  have e : (D.book.targets i:ℝ) + rods n q (i+1) < D.book.targets (i+1) + (rods n q i:ℝ) := by
    split at c <;> linarith only [h₁,h₂,c,(abs_lt.mp (D.step_error hi)).1]
  exact_mod_cast e

lemma strict_fall (hi : 2 ≤ i)
    (h₁ : pickChange n q h (i-1) + ((rods n q i:ℝ) - rods n q (i+1)) ≤ -4)
    (h₂ : pickChange n q h (i-2*long.toNat) + ((rods n q i:ℝ) - rods n q (i+1)) ≤ -4) :
    D.book.targets (i+1) + rods n q i < D.book.targets i + rods n q (i+1) := by
  have c := D.change_upper hi
  rw [max_def] at c
  have e : (D.book.targets (i+1):ℝ) + rods n q i < D.book.targets i + (rods n q (i+1):ℝ) := by
    split at c <;> linarith only [h₁,h₂,c,(abs_lt.mp (D.step_error hi)).2]
  exact_mod_cast e

end Base

end Furedi.Outer.Design
