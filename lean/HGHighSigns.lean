import HGHighTurns
import DWEval

/-!
# Two turning points at large height

The normalized derivative comparisons are used only where direct
gap comparisons do not determine the sign. The resulting interval
for each turning point is independent of the dimension and the mode.
-/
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

private lemma high_rise_rod (l : 1189*h ≤ 10000*i) (u : 10000*i ≤ 1203*h) :
    (4:ℝ) ≤ (rods n q i:ℝ) - rods n q (i+1) := by
  have hq := D.high_space hh
  have e := ((D.high_size hh).change_bounds hh (i:=h+i) (a:=11189) (b:=11203)
    (by omega) (by omega) (by omega)).2.trans SignCells.left_rod
  have w : 16*(h:ℝ)^2 ≤ W n := by exact_mod_cast D.square_room hh
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [div_le_iff₀ wp] at e
  rw [D.rod_gap (by omega) (by omega),D.rod_gap (by omega) (by omega),← add_assoc h i]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [e,w,sq_nonneg (h:ℝ)]

private lemma high_rise_type (l : 1189*h ≤ 10000*i) (u : 10000*i ≤ 1203*h)
    (tl : i ≤ t+2) (tu : t ≤ i) : 0 ≤ typeChange n q t := by
  have e := ((D.high_size hh).change_bounds hh (i:=h-(t+1)) (a:=8796) (b:=8812)
    (by omega) (by omega) (by omega)).2.trans SignCells.left_type
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [div_le_iff₀ wp,zero_mul,show h-(t+1)+1=h-t by omega] at e
  rw [typeChange,D.type_gap (by omega),D.type_gap (by omega)]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [e]

lemma high_rise (l : 1189*h ≤ 10000*i) (u : 10000*i ≤ 1203*h) :
    D.book.targets i + rods n q (i+1) < D.book.targets (i+1) + rods n q i := by
  have a := D.high_rise_rod hh l u
  have p : long.toNat ≤ 1 := by cases long <;> decide
  apply D.strict_rise (by omega) (by omega)
  · rw [min_eq_left (D.high_rise_type hh l u (by omega) (by omega)),zero_add]
    exact a
  rw [min_eq_left (D.high_rise_type hh l u (by omega) (by omega)),zero_add]
  exact a

private lemma high_fall_type (l : 8811*h ≤ 10000*i) (u : 10000*i ≤ 8834*h)
    (tl : i ≤ t+2) (tu : t ≤ i) :
    pickChange n q h t + ((rods n q i:ℝ) - rods n q (i+1)) ≤ -4 := by
  have hq := D.high_space hh
  have s := D.high_size hh
  have a := SignCells.right_type.trans
    (s.change_bounds hh (i:=h-(t+1)) (a:=1165) (b:=1190) (by omega) (by omega) (by omega)).1
  have b := SignCells.right_rod.trans
    (s.change_bounds hh (i:=h+i) (a:=18811) (b:=18834) (by omega) (by omega) (by omega)).1
  have w : 16*(h:ℝ)^2 ≤ W n := by exact_mod_cast D.square_room hh
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [le_div_iff₀ wp,show h-(t+1)+1=h-t by omega] at a
  rw [le_div_iff₀ wp] at b
  rw [pickChange,D.high_picked_gap hh (by omega),D.high_picked_gap hh (by omega),
    D.rod_gap (by omega) (by omega),D.rod_gap (by omega) (by omega),← add_assoc h i]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [a,b,w,sq_nonneg (h:ℝ)]

lemma high_fall (l : 8811*h ≤ 10000*i) (u : 10000*i ≤ 8834*h) :
    D.book.targets (i+1) + rods n q i < D.book.targets i + rods n q (i+1) := by
  have p : long.toNat ≤ 1 := by cases long <;> decide
  exact D.strict_fall (by omega) (D.high_fall_type hh l u (by omega) (by omega))
    (D.high_fall_type hh l u (by omega) (by omega))

theorem high_steps : EdgeSteps D :=
  ⟨fun _ => D.high_rise hh,fun _ => D.high_fall hh⟩

theorem high_signs : SignTest D.book := D.high_sign_of_steps hh (D.high_steps hh)

theorem high_sorted : ∃ a b, Tight h a b ∧ Sorted (Reserve.high h) D.book a b :=
  D.sorted_of_steps hh (D.high_steps hh)

end Base

end Furedi.Outer.Design
