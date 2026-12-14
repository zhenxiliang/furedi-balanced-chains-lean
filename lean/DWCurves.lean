import DWBookends

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Chart
open Round
variable {f g : ℕ → ℕ} {a b l u d e P k : ℕ}

namespace Accurate
variable {J : Frame} {D : Base n m q h X long} (H : Sorted (Reserve.high h) D.book a b)
    (L : Accurate J n q h X long a b) (s : Sizing n m q h X) (hh : 400≤h)
include s hh L

lemma rods_low : Sound J.rawL n h q H.axes.lowRod (q+2) := by
  constructor
  · intro t ht
    have e : t=0 := of_decide_eq_true ht
    rw [e,cut_zero,before_zero]
  · intro t ht
    obtain ⟨a,b⟩ := of_decide_eq_true ht
    exact H.low_rod_full (L.after_left a (decide_eq_true b))
  intro t ht
  obtain ⟨p,j⟩ := (Bool.and_eq_true _ _).mp ht
  have v := L.small (of_decide_eq_true p) (of_decide_eq_true j).2
  obtain ⟨a₁,a₂⟩ := L.at_point j
  have r := H.low_ratio400 s hh (cut h q t)
  rw [min_eq_left (by omega)] at r
  simp only [Frame.rawL,Round.sub,Round.neg,value_error]
  constructor <;> linarith only [r.1,r.2,a₁,a₂]

lemma rods_high : Sound J.rawH n h q H.axes.highRod (q+2) := by
  constructor
  · intro t ht
    obtain ⟨a,b⟩ := of_decide_eq_true ht
    exact H.high_rod_zero (L.late a b)
  · intro t ht
    have z : 30000<t := of_decide_eq_true ht
    exact H.high_rod_full (by simp [cut,z,show t≠0 by omega])
  intro t ht
  obtain ⟨p,j⟩ := (Bool.and_eq_true _ _).mp ht
  have v := L.after_right (of_decide_eq_true p) j
  obtain ⟨a₁,a₂⟩ := L.at_point j
  have r := H.high_ratio400 s hh (cut h q t)
  rw [max_eq_left (by omega)] at r
  simp only [Frame.rawH,Round.sub,value_error]
  constructor <;> linarith only [r.1,r.2,a₁,a₂,L.b_bounds.1,L.b_bounds.2]

lemma goals_low (ha : a≤q+1) : Sound J.goalL n h q H.axes.lowGoal (h+2) := by
  constructor
  · intro t ht
    obtain ⟨a,b⟩ := of_decide_eq_true ht
    exact H.low_goal_zero (L.small a b)
  · intro t ht
    obtain ⟨p,w⟩ := (Bool.and_eq_true _ _).mp ht
    have e := Round.mono.mpr (of_decide_eq_true w)
    rw [value_error] at e
    rw [←H.axes.low_total]
    exact H.low_goal_full_of_ratio400 s hh ha _ (e.trans (L.center p).1)
  intro t ht
  obtain ⟨a₁,a₂⟩ := L.center ht
  have r := H.low_goal_ratio400 s hh ha (cut h q t)
  simp only [Frame.goalL,Round.sub,Round.min_eq,Round.zero,value_error]
  exact ⟨le_trans (sub_le_sub (sub_le_sub (min_le_min a₁ le_rfl) L.a_bounds.2)
    le_rfl) r.1.le,r.2.trans (sub_le_sub (min_le_min a₂ le_rfl) L.a_bounds.1)⟩

lemma goals_high (ha : a≤q+1) : Sound J.goalH n h q H.axes.highGoal (h+2) := by
  constructor
  · intro t ht
    obtain ⟨p,w⟩ := (Bool.and_eq_true _ _).mp ht
    have e := Round.mono.mpr (of_decide_eq_true w)
    rw [Round.neg,value_error] at e
    exact H.high_goal_zero_of_ratio400 s hh ha _ ((L.center p).2.trans e)
  · intro t ht
    obtain ⟨a,b⟩ := of_decide_eq_true ht
    rw [←H.axes.high_total]
    exact H.high_goal_full (L.after_right a (decide_eq_true b))
  intro t ht
  obtain ⟨a₁,a₂⟩ := L.center ht
  have r := H.high_goal_ratio400 s hh ha (cut h q t)
  simp only [Frame.goalH,Round.sub,Round.add,Round.max_eq,Round.zero,value_error]
  exact ⟨le_trans (sub_le_sub (max_le_max a₁ le_rfl) le_rfl) r.1.le,
    r.2.le.trans (add_le_add (max_le_max a₂ le_rfl) le_rfl)⟩

end Accurate
end Chart

end
end Furedi.Outer.Design
