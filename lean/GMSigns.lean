import GMGap

/-! Uniform transition tests and explicit turning ranges for h ≥ 400. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Real ExactFlow
variable {a b : ℕ}
set_option exponentiation.threshold 4096
namespace Medium

structure Steps (D : Base n m q h X long) : Prop where
  rise : ∀ i, 1125*h ≤ 10000*i → 10000*i ≤ 1300*h →
    D.book.targets i + rods n q (i+1) < D.book.targets (i+1) + rods n q i
  fall : ∀ i, 8765*h ≤ 10000*i → 10000*i ≤ 8930*h →
    D.book.targets (i+1) + rods n q i < D.book.targets i + rods n q (i+1)

end Medium
namespace Base
variable (D : Base n m q h X long) (hh : 400 ≤ h)
include D hh

private lemma mid_rise_rod (l : 1125*h ≤ 10000*i) (u : 10000*i ≤ 1300*h) :
    (4:ℝ) ≤ (rods n q i:ℝ) - rods n q (i+1) := by
  have hq := D.mid_space hh
  have e := ((D.mid_size hh).mid_change_bounds hh (i:=h+i) (a:=11125) (b:=11300)
    (by omega) (by omega) (by omega)).2.trans Medium.left_rod
  have w : 100*(h:ℝ)^2 ≤ W n := by exact_mod_cast D.mid_square_room hh
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [div_le_iff₀ wp] at e
  rw [D.rod_gap (by omega) (by omega),D.rod_gap (by omega) (by omega),← add_assoc h i]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [e,w,sq_nonneg (h:ℝ)]

private lemma mid_rise_type (l : 1125*h ≤ 10000*i) (u : 10000*i ≤ 1300*h)
    (tl : i ≤ t+2) (tu : t ≤ i) : 0 ≤ typeChange n q t := by
  have e := ((D.mid_size hh).mid_change_bounds hh (i:=h-(t+1)) (a:=8675) (b:=8900)
    (by omega) (by omega) (by omega)).2.trans Medium.left_type
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [div_le_iff₀ wp,zero_mul,show h-(t+1)+1=h-t by omega] at e
  rw [typeChange,D.type_gap (by omega),D.type_gap (by omega)]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [e]

lemma mid_rise (l : 1125*h ≤ 10000*i) (u : 10000*i ≤ 1300*h) :
    D.book.targets i + rods n q (i+1) < D.book.targets (i+1) + rods n q i := by
  have a := D.mid_rise_rod hh l u
  have p : long.toNat ≤ 1 := by cases long <;> decide
  apply D.strict_rise (by omega) (by omega)
  · rw [min_eq_left (D.mid_rise_type hh l u (by omega) (by omega)),zero_add]
    exact a
  rw [min_eq_left (D.mid_rise_type hh l u (by omega) (by omega)),zero_add]
  exact a

private lemma mid_fall_type (l : 8765*h ≤ 10000*i) (u : 10000*i ≤ 8930*h)
    (tl : i ≤ t+2) (tu : t ≤ i) :
    pickChange n q h t + ((rods n q i:ℝ) - rods n q (i+1)) ≤ -4 := by
  have hq := D.mid_space hh
  have s := D.mid_size hh
  have a := Medium.right_type.trans
    (s.mid_change_bounds hh (i:=h-(t+1)) (a:=1045) (b:=1260) (by omega) (by omega) (by omega)).1
  have b := Medium.right_rod.trans
    (s.mid_change_bounds hh (i:=h+i) (a:=18765) (b:=18930) (by omega) (by omega) (by omega)).1
  have w : 100*(h:ℝ)^2 ≤ W n := by exact_mod_cast D.mid_square_room hh
  have wp : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  rw [le_div_iff₀ wp,show h-(t+1)+1=h-t by omega] at a
  rw [le_div_iff₀ wp] at b
  rw [pickChange,D.mid_picked_gap hh (by omega),D.mid_picked_gap hh (by omega),
    D.rod_gap (by omega) (by omega),D.rod_gap (by omega) (by omega),← add_assoc h i]
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  linarith only [a,b,w,sq_nonneg (h:ℝ)]

lemma mid_fall (l : 8765*h ≤ 10000*i) (u : 10000*i ≤ 8930*h) :
    D.book.targets (i+1) + rods n q i < D.book.targets i + rods n q (i+1) := by
  have p : long.toNat ≤ 1 := by cases long <;> decide
  exact D.strict_fall (by omega) (D.mid_fall_type hh l u (by omega) (by omega))
    (D.mid_fall_type hh l u (by omega) (by omega))

theorem mid_steps : Medium.Steps D :=
  ⟨fun _ => D.mid_rise hh,fun _ => D.mid_fall hh⟩

lemma mid_sign_of_steps (g : Medium.Steps D) : SignTest D.book := by
  refine ⟨D.mid_positive hh (by omega) (by omega),?_,?_⟩
  · intro i hi hu e
    by_cases k : 10000*i ≤ 1125*h
    · rw [D.mid_nonactive hh hi k] at e
      omega
    by_cases a : 1300*h ≤ 10000*(i+1)
    · exact D.mid_positive hh a (by omega)
    have := g.rise i (by omega) (by omega)
    omega
  intro i hi hu e
  by_cases k : 10000*i ≤ 8765*h
  · have := D.mid_positive hh (by omega) k
    omega
  by_cases a : 8930*h ≤ 10000*(i+1)
  · exact (D.mid_negative hh a (by omega)).le
  have := g.fall i (by omega) (by omega)
  omega

lemma mid_location {a b : ℕ} (p : 1 ≤ a) (la : a < h/2)
    (lb : h/2 ≤ b) (ub : b ≤ h+1) (C : Turns D.book a b) : Medium.Zone h a b := by
  constructor
  · by_contra! e
    have t := C.middle (a+1) (by omega) (by omega)
    rw [D.mid_nonactive hh (by omega) (by omega)] at t
    have w := D.mid_small_margin hh (i:=a+1) (by omega) (by omega)
    rw [Nat.eq_zero_of_le_zero t,mul_zero] at w
    have := ExactFlow.width_pos n
    omega
  · by_contra! e
    have z := D.mid_positive hh (i:=a) (by omega) (by omega)
    exact not_le_of_gt z (C.low _ le_rfl)
  · by_contra! e
    have z := D.mid_positive hh (i:=b+1) (by omega) (by omega)
    exact not_le_of_gt z (C.high _ (by omega))
  · by_contra! e
    have z := D.mid_negative hh (by omega) ub
    exact not_le_of_gt z (C.middle _ (by omega) le_rfl)

theorem mid_sorted :
    ∃ a b, Medium.Zone h a b ∧ Sorted (Reserve.high h) D.book a b := by
  obtain ⟨a,b,pa,la,lb,ub,C⟩ := (D.mid_sign_of_steps hh (D.mid_steps hh)).turns
  exact ⟨a,b,D.mid_location hh pa la lb ub C,D.q_mid,(D.mid_size hh).high_setup400 hh,
    D.mid_paid hh,C⟩

end Base

end Furedi.Outer.Design
