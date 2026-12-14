import DWAtlas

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

variable {Z : Frame} {D : Base n m q h X long}
open FiniteTable Rewire

structure Population (H : Sorted (Reserve.high h) D.book a b) (J : Frame) : Prop where
  left : signed (-J.au-unitError) ≤ (before H.axes.lowRod (q+2):ℝ)/W n ∧
    (before H.axes.lowRod (q+2):ℝ)/W n ≤ signed (-J.al)
  right : signed (J.bl-unitError) ≤ (before H.axes.highRod (q+2):ℝ)/W n ∧
    (before H.axes.highRod (q+2):ℝ)/W n ≤ signed J.bu

namespace Accurate
variable (H : Sorted (Reserve.high h) D.book a b) (L : Accurate Z n q h X long a b)
    (s : Sizing n m q h X) (hh : 400≤h)
include L s hh

lemma total (ha : a≤q+1) (hb : b≤q+1) : Population H Z := by
  have y := H.low_ratio400 s hh (q+2)
  have x := H.high_ratio400 s hh (q+2)
  rw [min_eq_right (by omega)] at y
  rw [max_eq_left (by omega),show q+2-1=q+1 by omega] at x
  have v : psiRatio n q h X long (q+1) = 0 := by
    rw [psiRatio,D.psi_end (by have := s.width;omega),trailing,if_neg (by omega)]
    simp
  rw [v,sub_zero] at x
  constructor
  · rw [Round.sub,Round.neg,Round.neg,value_error]
    constructor <;> linarith only [y.1,y.2,L.a_bounds.1,L.a_bounds.2]
  rw [Round.sub,value_error]
  constructor <;> linarith only [x.1,x.2,L.b_bounds.1,L.b_bounds.2]

lemma low_grid (T : Atlas) (ha : a≤q+1) (hb : b≤q+1)
    (ad : T.admitted Z.rawL Z.goalL (-Z.au-unitError) (-Z.al)) :
    H.axes.ValidGrid false (T.grid n h q) :=
  T.sound ad (L.rods_low H s hh) (L.goals_low H s hh ha)
    H.axes.low_total (L.total H s hh ha hb).left

lemma high_grid (T : Atlas) (ha : a≤q+1) (hb : b≤q+1)
    (ad : T.admitted Z.rawH Z.goalH (Z.bl-unitError) Z.bu) :
    H.axes.ValidGrid true (T.grid n h q) :=
  T.sound ad (L.rods_high H s hh) (L.goals_high H s hh ha)
    H.axes.high_total (L.total H s hh ha hb).right

end Accurate

end Chart
end
end Furedi.Outer.Design
