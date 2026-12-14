import RWMiddleTests

/-!
# Deterministic construction of the variable-width boxes

The two row and two column counters move forward only. Their next
breakpoints and the two population bounds determine the next cell.
The resulting list is validated independently, so exhausting the fuel
cannot silently accept an incomplete grid.
-/
namespace Furedi.Outer.Design.Middle
open Rewire Finset BooleanExtensions

def advance (read : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | r+1,i => if read (i+1) ≤ x then advance read x r (i+1) else i

def scan (read : ℕ → ℕ) (x m i : ℕ) := advance read x (m-i) i

def limit (read : ℕ → ℕ) (m i last : ℕ) := if i < m then min last (read (i+1)) else last

namespace AxisTable

def step (T : AxisTable) (p : Cell) : Cell :=
  let x := p.y
  let ru := fun i => (T.rows i).hi
  let rl := fun i => (T.rows i).lo
  let cu := fun i => (T.cols i).hi
  let cl := fun i => (T.cols i).lo
  let a := scan ru x T.rmax p.a
  let b := scan rl x T.rmax p.b
  let c := max T.cmin (scan cu x T.cmax p.c)
  let d := scan cl x T.cmax p.d
  let r := if x < T.pop.lo then T.pop.lo else T.pop.hi
  let y := limit ru T.rmax a (limit rl T.rmax b (limit cu T.cmax c (limit cl T.cmax d r)))
  ⟨x,y,a,b,c,d⟩

def walk (T : AxisTable) : ℕ → Cell → List Cell
  | 0,_ => []
  | fuel+1,p =>
    if p.y < T.pop.hi then
      let t := T.step p
      t :: T.walk fuel t
    else []

def cells (T : AxisTable) := T.walk (2*(T.rmax+T.cmax)+3) ⟨0,0,0,0,0,0⟩

end AxisTable

def Processed.tables (P : Processed) : Tables := ⟨P.low.cells,P.high.cells⟩

/-- Accumulate the smallest prefix of stock cells whose lower supply
pays the entire demand cutoff. If it cannot pay, all cells are used.
The candidate cap is still subjected to both inequalities. -/
def payUntil (T : AxisTable) : List Cell → ℕ → ℕ → ℕ
  | [],_,k => k
  | p::ps,v,k =>
    if v = 0 then k else
      let paid := if p.y ≤ T.pop.lo then p.width * (p.a-p.d) else 0
      payUntil T ps (v-paid) (max k p.d)

def Tables.pick (T : Tables) (P : Processed) (h d : ℕ) :=
  let Y := Reserve.middle h
  let right := throughD T.low d + (extra P d).hi
  payUntil P.high T.high right (Y.J + (Y.d₀-1))

def Processed.test (P : Processed) (h nlo nhi : ℕ) :=
  P.tables.certify P h nlo nhi (P.tables.pick P h)

variable {n m q h nlo nhi X : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.middle h) A}
    {Z : Axes F} {P : Processed}

namespace Processed.Sound
variable (C : P.Sound Z) (D : Domain n h nlo nhi) (s : Sizing n m q h X)

noncomputable def from_test (ok : P.test h nlo nhi) : F.Check :=
  C.checked D (T := P.tables) (P.tables.pick P h) ok

include C D s

theorem minimum (ok : P.test h nlo nhi) : BalancedMin n :=
  s.from_matrix s.middle_setup (C.from_test D ok)

theorem central (ok : P.test h nlo nhi)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  s.from_matrix_central s.middle_setup (C.from_test D ok) π hπ

end Processed.Sound
end Furedi.Outer.Design.Middle
