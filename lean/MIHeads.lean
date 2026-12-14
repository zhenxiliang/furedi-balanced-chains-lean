import MIHalf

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

/-- Half-volume is a short sum of enclosed ranks plus a geometric tail.
No evaluation of the enormous exact W_n is needed. -/
def boundRest (k U : ℕ) (r : Band) : Band :=
  ⟨0,roundUp (r.hi*(U-(k+1))) (2*k+2)⟩

def residual (h k L U : ℕ) : Band :=
  Band.total (curve L U) (k+1) + boundRest k U (curve L U k) - Band.constant (h*S)

def allowed (long : Bool) : Band :=
  if long then ⟨S/2,S⟩ else ⟨0,S/2⟩

def remainder (h L U : ℕ) (long : Bool) : Band :=
  (residual h (8*h) L U).meet (allowed long)

lemma enclosed_tail (odd : n=2*m+1) (lo : L≤m+1) (hi : m+1≤U) (le : k≤m) :
    (boundRest k U (curve L U k)).Holds n
      (∑ j∈range (m-k),n.choose (m-(k+1+j))) := by
  refine ⟨by simp [boundRest],over (widths odd lo hi le).1 (show 0<2*k+2 by omega) ?_⟩
  rw [mul_comm]
  exact (tail_rest odd le).trans ((Nat.mul_comm _ _).trans_le
    (Nat.mul_le_mul_left _ (show m-k ≤ U-(k+1) by omega)))

lemma enclosed_mass (s : Sizing n m q h X) (lo : L≤m+1) (hi : m+1≤U) (le : k≤m) :
    (residual h k L U).Holds n X := by
  have y := Band.total_holds (k:=k+1) (f:=curve L U) (g:=fun i => n.choose (m-i))
    (fun i a => (widths s.odd lo hi (by omega : i≤m)).1)
  have f := y.add (enclosed_tail s.odd lo hi le)
  rw [half_split s.odd le,s.split] at f
  have b := f.sub ((Band.whole n).times h)
  rw [Nat.add_sub_cancel_left] at b
  exact b

lemma enclosed_mode (D : Base n m q h X long) : (allowed long).Holds n X := by
  have h := D.mode
  have t := D.rem
  unfold allowed
  split
  · next e =>
    rw [if_pos e] at h
    constructor <;> dsimp [S] <;> omega
  next e =>
    rw [if_neg e] at h
    constructor <;> dsimp [S] <;> omega

theorem inputs (s : Sizing n m q h X) (D : Base n m q h X long)
    (lo : L≤m+1) (hi : m+1≤U) :
    Bounds n m h X L U (curve L U) (grad L U) (remainder h L U long) := by
  have b := s.wide
  exact ⟨lo,hi,(enclosed_mass s lo hi (by omega)).meet (enclosed_mode D),
    fun _ t => (widths s.odd lo hi (by omega)).1,
    fun _ t => (widths s.odd lo hi (by omega)).2⟩

lemma Band.Holds.live {x : ℕ} (h : I.Holds n x) : I.lo ≤ I.hi :=
  Nat.le_of_mul_le_mul_right (h.1.trans h.2) (width_pos n)

end Middle

end
end Furedi.Outer.Design
