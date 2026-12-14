import MIHeads
import RWPad

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
open Rewire
variable {L U a b j t : ℕ} {I J : Band}

def leftM (h : ℕ) := h^2 * 10^10 / 7853981634
def rightM (h : ℕ) := (h+1)^2 * 10^10 / 7853981633

lemma positive (hh : 40≤h) : 1 ≤ leftM h := by
  rw [leftM,Nat.le_div_iff_mul_le (by decide)]
  nlinarith

lemma window (s : Sizing n m q h X) :
    leftM h ≤ m+1 ∧ m+1 ≤ rightM h := by
  have r := s.height
  have a := s.wide
  obtain ⟨l,u⟩ := wallis (show 256≤m+1 by omega)
  obtain ⟨w,k⟩ := half_sandwich s.split s.rem s.odd
  rw [cLo,Nat.cast_succ] at l
  rw [cHi,Nat.cast_succ] at u
  constructor
  · rw [leftM,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by decide)]
    have : (h:ℝ)^2 * 10^10 < ((m:ℝ)+1+1)*7853981634 := by linarith only [w,u]
    exact_mod_cast this
  rw [rightM,Nat.le_div_iff_mul_le (by decide)]
  have : ((m:ℝ)+1)*7853981633 ≤ ((h:ℝ)+1)^2 *10^10 := by linarith only [l,k]
  exact_mod_cast this

lemma domain (s : Sizing n m q h X) (hh : h<10000) (p : 0<L)
    (l : L≤m+1) (u : m+1≤U) : Domain n h (2*L-1) (2*U-1) := by
  have z := s.odd
  have t := s.start
  exact ⟨by omega,s.height,hh,by omega,by omega,by omega⟩

/-- Only dimensions admitting at least one of the two phase intervals
can survive a negative test of the enclosure. -/
theorem compatible (s : Sizing n m q h X) (D : Base n m q h X long)
    (lo : L≤m+1) (hi : m+1≤U) :
    (remainder h L U long).lo ≤ (remainder h L U long).hi :=
  (inputs s D lo hi).rem.live

end Middle

end
end Furedi.Outer.Design
