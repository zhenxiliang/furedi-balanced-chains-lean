import IMEvaluate
import RWCoarse
import RWShiftModel

/-!
# Local extrema from checked brackets

A bracket for each turning index replaces a scan over the full height.
The endpoints themselves are verified by sign comparisons. Two more
checks localize the split of the target columns, independently of how
all six indices were proposed.
-/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

structure Bracket where
  al : ℕ
  ah : ℕ
  bl : ℕ
  bh : ℕ
  deriving DecidableEq, Repr

structure Ends where
  low : ℕ
  high : ℕ
  deriving DecidableEq, Repr

namespace Model
variable (A : Model h long)

def definiteLow (i : ℕ) := decide ((A.target i).hi < (A.rods i).lo)
def definiteHigh (i : ℕ) := decide ((A.rods i).hi < (A.target i).lo)

def bracket : Bracket :=
  ⟨bisect (fun i => !A.definiteLow i) 12 2 (h/2) - 1,
   bisect A.definiteHigh 12 2 (h/2) - 1,
   bisect (fun i => !A.definiteHigh i) 12 (h/2+1) (h+2) - 1,
   bisect A.definiteLow 12 (h/2+1) (h+2) - 1⟩

def checkBracket (c : Bracket) : Bool :=
  1 ≤ c.al && c.al ≤ c.ah && c.ah < h/2 && h/2 ≤ c.bl && c.bl ≤ c.bh && c.bh ≤ h+1 &&
  (c.al == 1 || A.definiteLow c.al) && A.definiteHigh (c.ah+1) &&
  A.definiteHigh c.bl && (c.bh == h+1 || A.definiteLow (c.bh+1))

def floorFrom (a : ℕ) : ℕ → Band
  | 0 => A.shiftWalk a
  | k+1 => (floorFrom a k).least (A.shiftWalk (a+(k+1)))

def topFrom (b : ℕ) : ℕ → Band
  | 0 => A.shiftWalk b
  | k+1 => (topFrom b k).most (A.shiftWalk (b+(k+1)))

def backFrom (b : ℕ) : ℕ → Band
  | 0 => A.shiftWalk b
  | k+1 => (backFrom b k).most (A.shiftWalk (b-(k+1)))

variable (c : Bracket)

def floorAt (k : ℕ) :=
  if k < c.al then A.shiftWalk k else A.floorFrom c.al (min k c.ah-c.al)

def topAt (k : ℕ) :=
  if k < c.bl then A.shiftWalk k else A.topFrom c.bl (min k c.bh-c.bl)

def backAt (k : ℕ) :=
  if c.bh < k then A.shiftWalk k else A.backFrom c.bh (c.bh-max k c.bl)

variable (v : ℕ → Adjust)

def lowN (k : ℕ) := Band.constant S - A.floorAt c (k-1) - (v k).adjLow
def highN (k : ℕ) :=
  if k ≤ c.bl+1 then 0 else A.topAt c c.bh - A.backAt c (k-1) - (v k).adjHigh

def lowPopulation := A.lowN c v (3*h+1)
def highPopulation := A.topAt c c.bh - Band.constant S - (v (3*h+1)).adjHigh

def net (k : ℕ) :=
  if k ≤ c.al+1 then 0 else A.topAt c (k-1) - A.floorAt c (k-1) - (v k).adjPos

def ends : Ends :=
  let l := A.lowPopulation c v
  ⟨bisect (fun i => decide (l.hi ≤ (A.net c v (i+1)).lo)) 12 (c.al+1) c.bh,
   bisect (fun i => decide (l.lo < (A.net c v (i+1)).hi)) 12 (c.al+1) c.bh⟩

def checkEnds (e : Ends) : Bool :=
  let l := A.lowPopulation c v
  e.low ≤ c.bh && e.high ≤ c.bh &&
    (e.low == c.bh || l.hi ≤ (A.net c v (e.low+1)).lo) &&
    (e.high ≤ c.al+1 || (A.net c v e.high).hi ≤ l.lo)

def adjustedHigh (k : ℕ) :=
  if c.ah+1 ≤ k then
    (A.topAt c (k-1) + (v (3*h+1)).adjLow) - (Band.constant S + (v k).adjPos)
  else A.net c v k - A.lowPopulation c v

def narrow (e : Ends) : Processed :=
  let L := A.lowPopulation c v
  { low := ⟨A.lowN c v,fun k => (A.net c v k).least L,L,c.ah,e.low,c.al+1⟩
    high := ⟨A.highN c v,A.adjustedHigh c v,A.highPopulation c v,3*h+1,c.bh,e.high⟩
    additions := A.additions }

def withBrackets (c : Bracket) (v : ℕ → Adjust) : Bool :=
  A.checkBracket c && A.checkEnds c v (A.ends c v)

def clipped (c : Bracket) (v : ℕ → Adjust) : Processed :=
  A.narrow c v (A.ends c v)

end Model

def narrowTest (h : ℕ) (long : Bool) (L U : ℕ) (R D : ℕ → Band) (p : Band) : Bool :=
  let A := Model.mk (h:=h) (long:=long) R D p
  A.withBrackets A.bracket (fastAdjustSum h (2*L-1) (2*U-1))

def narrowTable (h : ℕ) (long : Bool) (L U : ℕ) (R D : ℕ → Band) (p : Band) : Processed :=
  let A := Model.mk (h:=h) (long:=long) R D p
  A.clipped A.bracket (fastAdjustSum h (2*L-1) (2*U-1))

end Furedi.Outer.Design.Middle
