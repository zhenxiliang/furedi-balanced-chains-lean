import IMNarrow

/-! Soundness of the local extrema on the two checked brackets. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

structure Encloses (h a b : ℕ) (c : Bracket) : Prop where
  left : c.al ≤ a
  low : a ≤ c.ah
  center : c.ah < h/2
  half : h/2 ≤ c.bl
  high : c.bl ≤ b
  right : b ≤ c.bh
  last : c.bh ≤ h+1

namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b) {c : Bracket}
include F

lemma enclosed (ha : 1 ≤ a) (ok : A.checkBracket c) : Encloses h a b c := by
  simp only [Model.checkBracket,Bool.and_eq_true,Bool.or_eq_true,
    Model.definiteLow,Model.definiteHigh,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,al⟩,ah⟩,bl⟩,bh⟩,e⟩,x⟩,y⟩,z⟩,w⟩ := ok
  have t := F.tall
  have r := F.above
  have s := F.below
  have l := F.last
  have C := F.sorted.cuts
  refine ⟨?_,?_,ah,bl,?_,?_,e⟩
  · rcases x with x|x
    · omega
    have p := (F.toContext.target _).firm (F.toContext.rods (i:=c.al) (by omega)) x
    exact le_of_not_gt (fun g => not_le_of_gt p (C.middle _ g (by omega)))
  · have p := (F.toContext.rods (i:=c.ah+1) (by omega)).firm (F.toContext.target _) y
    exact le_of_not_gt fun g => not_le_of_gt p (C.low _ g)
  · have p := (F.toContext.rods (i:=c.bl) (by omega)).firm (F.toContext.target _) z
    exact le_of_not_gt fun g => not_le_of_gt p (C.high _ g)
  rcases w with w|w
  · omega
  have p := (F.toContext.target _).firm (F.toContext.rods (i:=c.bh+1) (by omega)) w
  exact le_of_not_gt fun g => not_le_of_gt p (C.middle _ (by omega) g)

lemma floorFrom (hi : i ≤ a) (hk : i+k ≤ 3*h) :
    (A.floorFrom i k).Holds n (translated n q h X long (min (i+k) a)) := by
  induction k with
  | zero =>
    rw [Model.floorFrom,add_zero,min_eq_left hi]
    exact F.toContext.shiftWalk hk
  | succ k ih =>
    rw [Model.floorFrom,← add_assoc,← Walk.min_step F.sorted.cuts]
    exact (ih (by omega)).least (F.toContext.shiftWalk hk)

lemma topFrom (hi : a ≤ i) (hu : i ≤ b) (hk : i+k ≤ 3*h) :
    (A.topFrom i k).Holds n (translated n q h X long (min (i+k) b)) := by
  induction k with
  | zero =>
    rw [Model.topFrom,add_zero,min_eq_left hu]
    exact F.toContext.shiftWalk hk
  | succ k ih =>
    rw [Model.topFrom,← add_assoc,← Walk.max_step F.sorted.cuts (by omega)]
    exact (ih (by omega)).most (F.toContext.shiftWalk hk)

lemma backFrom (hi : b ≤ i) (hu : i ≤ 3*h) (hk : k ≤ i) :
    (A.backFrom i k).Holds n (translated n q h X long (max (i-k) b)) := by
  induction k with
  | zero =>
    rw [Model.backFrom,Nat.sub_zero,max_eq_left hi]
    exact F.toContext.shiftWalk hu
  | succ k ih =>
    rw [Model.backFrom,← Walk.back_step F.sorted.cuts,show i-(k+1)+1=i-k by omega]
    exact (ih (by omega)).most (F.toContext.shiftWalk (by omega))

variable (hc : Encloses h a b c)
include hc

lemma floorAt (hi : i ≤ 3*h) :
    (A.floorAt c i).Holds n (translated n q h X long (min i a)) := by
  have l := hc.left
  have u := hc.low
  rw [Model.floorAt]
  split
  · rw [min_eq_left (by omega)]
    exact F.toContext.shiftWalk hi
  have v := F.floorFrom l (k:=min i c.ah-c.al) (by omega)
  rwa [show min (c.al+(min i c.ah-c.al)) a = min i a by omega] at v

lemma topAt (hi : i ≤ 3*h) :
    (A.topAt c i).Holds n (translated n q h X long (min i b)) := by
  have l := hc.high
  have u := hc.right
  rw [Model.topAt]
  split
  · rw [min_eq_left (by omega)]
    exact F.toContext.shiftWalk hi
  have v := F.topFrom (by have := F.above;have := hc.half;omega) l
    (k:=min i c.bh-c.bl) (by omega)
  rwa [show min (c.bl+(min i c.bh-c.bl)) b = min i b by omega] at v

lemma backAt (hi : i ≤ 3*h) :
    (A.backAt c i).Holds n (translated n q h X long (max i b)) := by
  have l := hc.high
  have u := hc.right
  rw [Model.backAt]
  split
  · rw [max_eq_left (by omega)]
    exact F.toContext.shiftWalk hi
  have v := F.backFrom u (by have := F.tall;have := hc.last;omega)
    (k:=c.bh-max i c.bl) (by omega)
  rwa [show max (c.bh-(c.bh-max i c.bl)) b = max i b by omega] at v

lemma local_max : (A.topAt c c.bh).Holds n (translated n q h X long b) := by
  have v := F.topAt hc (i:=c.bh) (by have := hc.last;have := F.tall;omega)
  rwa [min_eq_right hc.right] at v

end Frame

end Furedi.Outer.Design.Middle
