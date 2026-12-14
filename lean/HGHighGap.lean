import HGHighType
import RWHighPay

/-! Main-minus-rod comparisons on fixed cells and the explicit margins
needed to pay for all the high-dimensional reserve classes. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Round
namespace Base
variable (D : Base n m q h X long) (hh : 10000 ≤ h)
include D hh

lemma shifted_window {a b t : ℕ} (hi : 1203*h ≤ 10000*i) (hj : i ≤ h+1)
    (tl : i ≤ t+2) (tu : t ≤ i) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    real (glo (10000-b) (10002-a)) ≤ h*(picked n q h t:ℝ)/W n ∧
      h*(picked n q h t:ℝ)/W n ≤ real (ghi (10000-b) (10002-a)) := by
  rw [D.high_picked_gap hh (by omega)]
  apply (D.high_size hh).gap_bounds hh (by omega)
  · rw [Nat.sub_mul];omega
  rw [Nat.sub_mul];omega

lemma mix_window {a b : ℕ} (hi : 1203*h ≤ 10000*i) (hj : i ≤ h+1)
    (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    real (glo (10000-b) (10002-a)) ≤ h*targetMix n q h X long i/W n ∧
      h*targetMix n q h X long i/W n ≤ real (ghi (10000-b) (10002-a)) := by
  have o : long.toNat ≤ 1 := by cases long <;> decide
  obtain ⟨a₁,a₂⟩ := D.shifted_window hh hi hj (t:=i-1) (by omega) (by omega) l u
  obtain ⟨b₁,b₂⟩ := D.shifted_window hh hi hj (t:=i-2*long.toNat) (by omega) (by omega) l u
  have e : h*targetMix n q h X long i/W n =
      blend (share n q X) (h*(picked n q h (i-1):ℝ)/W n)
        (h*(picked n q h (i-2*long.toNat):ℝ)/W n) := by unfold targetMix blend;ring
  rw [e]
  exact ⟨(le_min a₁ b₁).trans (blend_bounds D.share_bounds.1 D.share_bounds.2).1,
    (blend_bounds D.share_bounds.1 D.share_bounds.2).2.trans (max_le a₂ b₂)⟩

lemma rod_window {a b : ℕ} (hi : 0 < i) (hj : i ≤ 3*h)
    (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    real (glo (10000+a) (10000+b)) ≤ h*(rods n q i:ℝ)/W n ∧
      h*(rods n q i:ℝ)/W n ≤ real (ghi (10000+a) (10000+b)) := by
  rw [D.rod_gap hi (by have := D.high_space hh;omega)]
  apply (D.high_size hh).gap_bounds hh (by omega)
  · rw [Nat.add_mul];omega
  rw [Nat.add_mul];omega

lemma positive_cell {a b v : ℕ} (hi : 1203*h ≤ 10000*i) (hj : i ≤ h+1)
    (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) (e : SignCells.positive v a b) :
    h*(rods n q i:ℝ) + real v * W n ≤ h*targetMix n q h X long i := by
  have p := (D.mix_window hh hi hj l u).1
  have r := (D.rod_window hh (by omega) (by omega) l u).2
  have c := SignCells.real_le_of_sum (of_decide_eq_true e)
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have z := (add_le_add_right r (real v)).trans (c.trans p)
  rw [le_div_iff₀ w,add_mul,div_mul_cancel₀ _ w.ne'] at z
  exact z

lemma negative_cell {a b v : ℕ} (hi : 1203*h ≤ 10000*i) (hj : i ≤ h+1)
    (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) (e : SignCells.negative v a b) :
    h*targetMix n q h X long i + real v * W n ≤ h*(rods n q i:ℝ) := by
  have p := (D.mix_window hh hi hj l u).2
  have r := (D.rod_window hh (by omega) (by omega) l u).1
  have c := SignCells.real_le_of_sum (of_decide_eq_true e)
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have z := (add_le_add_right p (real v)).trans (c.trans r)
  rw [le_div_iff₀ w,add_mul,div_mul_cancel₀ _ w.ne'] at z
  exact z

lemma high_positive (l : 1203*h ≤ 10000*i) (u : 10000*i ≤ 8811*h) :
    rods n q i < D.book.targets i := by
  obtain ⟨a,b,ha,hb,e⟩ := SignCells.above l u
  have v := D.positive_cell hh l (by omega) ha hb e
  rw [SignCells.normal] at v
  have w : 20000*(h:ℝ) ≤ W n := by exact_mod_cast D.linear_room hh
  apply D.mix_positive (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by exact_mod_cast (by omega : 0<h))
  linarith only [w,v]

lemma high_negative (l : 8834*h ≤ 10000*i) (u : i ≤ h+1) :
    D.book.targets i < rods n q i := by
  obtain ⟨a,b,ha,hb,e⟩ := SignCells.below l (by omega)
  have v := D.negative_cell hh (by omega) u ha hb e
  rw [SignCells.normal] at v
  have w : 20000*(h:ℝ) ≤ W n := by exact_mod_cast D.linear_room hh
  apply D.mix_negative (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ) by exact_mod_cast (by omega : 0<h))
  linarith only [w,v]

lemma middle_margin (l : 15*h ≤ 100*i) (u : 100*i ≤ 54*h) :
    W n ≤ 1000*h*D.book.rawCols i := by
  obtain ⟨a,b,ha,hb,e⟩ := SignCells.paid (i:=i) (h:=h) (by omega) (by omega)
  have v := D.positive_cell hh (by omega) (by omega) ha hb e
  rw [show real (7*10^16) = 7/100 by norm_num [real,Round.scale]] at v
  have w : 20000*(h:ℝ) ≤ W n := by exact_mod_cast D.linear_room hh
  have r := mul_le_mul_of_nonneg_left (abs_lt.mp
    (D.target_error (i:=i) (by omega))).1.le (Nat.cast_nonneg (α:=ℝ) h)
  rw [Book.rawCols]
  have z : rods n q i ≤ D.book.targets i :=
    (D.high_positive hh (by omega) (by omega)).le
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub z]
  norm_num
  linarith only [w,v,r,Nat.cast_nonneg (α:=ℝ) h]

lemma small_margin (l : 0 < i) (u : 10000*i ≤ 1189*h) :
    W n ≤ 2*h*rods n q i := by
  have e := SignCells.small_rod.trans
    (D.rod_window hh l (by omega) (a:=0) (by omega) u).1
  rw [le_div_iff₀ (Nat.cast_pos.mpr (ExactFlow.width_pos _))] at e
  exact_mod_cast (show (W n:ℝ) ≤ 2*h*(rods n q i:ℝ) by linarith only [e])

lemma high_margins : HighMargins D.book := by
  constructor
  · intro i l u
    rw [Book.rawRows,D.high_nonactive hh (by omega) (by omega),Nat.sub_zero]
    have e := D.small_margin hh (i:=i) (by omega) (by omega)
    exact e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  · exact fun _ => D.middle_margin hh
  intro i l u
  have g : 1/1000 ≤ real (glo 25000 31000) := by
    have e : 10^15 ≤ glo 25000 31000 := by decide +kernel
    apply le_trans (b:=real (10^15))
    · norm_num [real,Round.scale]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) sp.le
  have r := g.trans (D.rod_window hh (i:=i) (by omega) (by omega)
    (a:=15000) (b:=21000) (by omega) (by omega)).1
  rw [le_div_iff₀ (Nat.cast_pos.mpr (ExactFlow.width_pos _))] at r
  rw [Book.rawRows,D.targets,D.main_end (by omega),Nat.sub_zero]
  exact_mod_cast (show (W n:ℝ) ≤ 1000*h*(rods n q i:ℝ) by linarith only [r])

lemma high_paid : Paid (Reserve.high h) D.book :=
  (D.high_margins hh).paid (D.high_size hh) hh

end Base

end Furedi.Outer.Design
