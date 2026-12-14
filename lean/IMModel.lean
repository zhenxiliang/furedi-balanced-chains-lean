import IMBlend
import HGWeight
import HGHighType

/-! Data calculated at a single middle-height interval. Bounds on the
rank array, differences and fractional remainder are supplied separately.
The signed cumulative walk is translated by +W to use natural numbers. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

structure Model (h : ℕ) (long : Bool) where
  R : ℕ → Band
  D : ℕ → Band
  p : Band

def translated (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  (psi n q h X long i + (W n:ℤ)).toNat

namespace Model
variable (A : Model h long)

def pool := A.R (h+1)
def exchange := if long then Band.constant S - A.p else A.p
def first := A.D (h+1)
def firstPairs := A.exchange.least A.first
def firstUse := if long then 0 else A.first - A.firstPairs
def lambda := Band.ratio ((A.exchange-A.first).least A.pool) A.pool
def rods (i : ℕ) := if i=0 then 0 else A.D (h+i)
def kind (t : ℕ) := if t < h then A.D (h-t) else 0

def chosen (t : ℕ) :=
  if 2 ≤ t ∧ t < h then (A.kind t).least (A.pool + A.R (h-(t+1)) - Band.constant S) else 0

def cumul (t : ℕ) :=
  if t ≤ 2 then 0 else A.pool + A.R (h-t) - Band.constant S

def target (i : ℕ) :=
  if 2 ≤ i ∧ i ≤ h+1 then (A.lambda.mix (A.chosen (i-1))
    (A.chosen (i-2*long.toNat))).widen 2
  else if i=1 then A.first else 0

def walk (i : ℕ) :=
  if i ≤ 1 then Band.constant S
  else if h+1 ≤ i then Band.constant S + A.R (h+i)
  else
    (Band.constant S - A.pool) + A.R (h+i) +
      (A.lambda.mix (A.cumul i) (A.cumul (i+1-2*long.toNat))).widen 1

def aux (t : ℕ) :=
  if t=0 then A.D h - A.firstPairs
  else ((A.kind t).least (Band.constant S - A.R (h-t) - A.pool)) -
    (if t=1 then A.firstUse else 0)

def want := (A.exchange - A.R h).times 2
def left (t : ℕ) := A.want - Band.total A.aux t
def taken (t : ℕ) := (A.aux t).least (A.left t)
def fixed (t : ℕ) := A.aux t - A.taken t
def fixedAt (i : ℕ) :=
  if long.toNat ≤ i ∧ i-long.toNat < h then A.fixed (i-long.toNat) else 0
def pairedAt (i : ℕ) :=
  if i%2=1 ∧ i/2 < h then A.taken (i/2) else 0
def additions (i : ℕ) :=
  let p := A.pairedAt i
  (A.fixedAt i + (⟨p.lo/2,p.hi/2+1⟩ : Band)).widen h

end Model

/-- The interval is used only when it contains the parameters of the
dimension under consideration. -/
structure Context (n m q h X L U : ℕ) (long : Bool) (A : Model h long) : Prop where
  sizing : Sizing n m q h X
  base : Base n m q h X long
  top : h < 400
  box : Bounds n m h X L U A.R A.D A.p

namespace Context
variable {A : Model h long} (E : Context n m q h X L U long A)
include E

lemma room : S ≤ W n := by
  have e := interval_width (n:=n) (by have := E.sizing.start;omega)
  unfold S
  omega

lemma wide : 49*h ≤ q := E.sizing.width
lemma tall : 40 ≤ h := E.sizing.height

lemma domain (hl : 1 ≤ L) : Domain n h (2*L-1) (2*U-1) := by
  have a := E.sizing.odd
  have b := E.box.low
  have c := E.box.high
  exact ⟨by have := E.sizing.start;omega,E.tall,by have := E.top;omega,by omega,by omega,by omega⟩

lemma pool : A.pool.Holds n (n.choose (q-1)) := by
  have a := E.box.width (h+1) (by have := E.tall;omega)
  rw [show m-(h+1)=q-1 by have := E.sizing.cut;omega] at a
  exact a

lemma exchange : A.exchange.Holds n (Design.exchange n X) := by
  have a := E.base.mode
  unfold Model.exchange Design.exchange
  split
  · next e => rw [if_pos e] at a;rw [min_eq_right (by omega)];exact (Band.whole n).sub E.box.rem
  next e => rw [if_neg e] at a;rw [min_eq_left (by omega)];exact E.box.rem

lemma rods (hi : i ≤ 3*h) : (A.rods i).Holds n (Design.rods n q i) := by
  rw [Model.rods]
  split
  · rename_i e
    rw [e,rods_zero]
    exact Band.zero _
  rw [E.base.rod_gap (by omega) (by have := E.wide;omega)]
  exact E.box.step _ (by omega)

lemma first : A.first.Holds n (firstCount n q) := by
  have e := E.rods (i:=1) (by have := E.tall;omega)
  rw [E.base.rods_one,Model.rods,if_neg (by norm_num)] at e
  exact e

lemma firstPairs : A.firstPairs.Holds n (Design.firstPairs n q X) :=
  E.exchange.least E.first

lemma firstUse : A.firstUse.Holds n (initialOnes n q X long) := by
  rw [Model.firstUse,initialOnes]
  split
  · exact Band.zero _
  exact E.first.sub E.firstPairs

lemma lambda : A.lambda.Rate (share n q X) := by
  have a := ((E.exchange.sub E.first).least E.pool)
  rw [min_comm] at a
  exact Band.ratio_holds a E.pool (min_le_left _ _) E.base.pool_pos

lemma kind (ht : t < h) : (A.kind t).Holds n (posType n q t) := by
  rw [Model.kind,if_pos ht,E.base.type_gap ht]
  exact E.box.step _ (by omega)

lemma chosen (t : ℕ) : (A.chosen t).Holds n (picked n q h t) := by
  rw [Model.chosen]
  split
  · rename_i e
    have c := E.box.width (h-(t+1)) (by omega)
    rw [show m-(h-(t+1))=q+t+1 by have := E.sizing.cut;omega] at c
    rw [E.base.picked_formula e.2]
    exact (E.kind e.2).least ((E.pool.add c).sub (Band.whole n))
  · by_cases k : t < h
    · rw [E.base.picked_zero (by omega)]
      exact Band.zero _
    rw [E.base.picked_end (by omega)]
    exact Band.zero _

lemma cumul (t : ℕ) : (A.cumul t).Holds n (mainBefore n q h t) := by
  rw [Model.cumul]
  split
  · rename_i e
    rw [E.base.before_zero e]
    exact Band.zero _
  have c := E.box.width (h-t) (by omega)
  rw [show m-(h-t)=q+min t h by have := E.sizing.cut;omega] at c
  exact (E.pool.add c).sub (Band.whole n)

lemma target (i : ℕ) : (A.target i).Holds n (E.base.book.targets i) := by
  rw [Model.target]
  split
  · rename_i hi
    exact (E.lambda.mix_real (E.chosen _) (E.chosen _)).approx E.room (E.base.target_error hi.1).le
  rw [E.base.targets]
  split
  · rename_i e
    rw [e,E.base.main_one]
    exact E.first
  by_cases hz : i=0
  · rw [hz,E.base.main_start]
    exact Band.zero _
  rw [E.base.main_end (by omega)]
  exact Band.zero _

end Context

end Furedi.Outer.Design.Middle
