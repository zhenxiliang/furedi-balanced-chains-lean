import FTSound

/-!
# Compact input encoding for local certificates

Each retained length has a default pattern and a few exceptions specified
in units of 2⁻⁶⁴ of that column. Patterns are written as base (h+1)²
numerals. The decoding and the reserve adjustments only propose an
integer stock. The soundness theorem checks the entire stock afresh,
so correctness does not depend on any property of the compression.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Column := ℕ × List (ℕ × ℕ)
abbrev Program := List Column

def readTile (h w : ℕ) : Tile :=
  let a := w % (h+1) - 1
  let b := w / (h+1) % (h+1)
  if b=0 then .one a else .swap a (b-1)

def readMore (h : ℕ) : ℕ → ℕ → List Tile
  | 0,_ => []
  | fuel+1,w =>
    if w=0 then [] else readTile h w :: readMore h fuel (w / (h+1)^2)

def unpack (h K w : ℕ) : Pattern :=
  ⟨readTile h w,readMore h (K+1) (w/(h+1)^2)⟩

def rowStock (h K c : ℕ) (r : Column) : Stock :=
  let exceptions := r.2.map fun v => (c*v.1/2^64,unpack h K v.2)
  (c - (exceptions.map Prod.fst).sum,unpack h K r.1) :: exceptions

def decode (h K : ℕ) (capacity : ℕ → ℕ) : ℕ → Program → Stock
  | _,[] => []
  | k,r :: rs => rowStock h K (capacity k) r ++ decode h K capacity (k+1) rs

def fillBasis (h : ℕ) (long : Bool) (z : Tile) (ts : List Tile) : Pattern :=
  let p : Pattern := ⟨z,ts⟩
  p.extend long (h+6 - p.extent long)

/-- Two reserve patterns using the same number of sites. -/
def basis (h : ℕ) (long style : Bool) (t : ℕ) : Pattern × Pattern :=
  if long then
    let f := fillBasis h true (.one 0)
    if t=0 then
      if style then (f [.swap 0 0],f [.one 0])
      else (fillBasis h true (.swap 0 0) [],f [])
    else if t=1 then (f [.swap 1 1],f [.one 2])
    else if t=2 then (f [.swap 1 2],f [.one 1,.one 1])
    else (f [.one t],f (filler true (t+1)))
  else
    let f := fillBasis h false (.swap 0 1)
    if t=1 then (f [.one 1,.one 1,.one 1],f [.swap 1 1])
    else (f [.one t],f (List.replicate t (.one 1)))

def units (R u : ℕ) (p : Pattern × Pattern) : Stock :=
  [(u,p.1),(2*R-u,p.2)]

def digit (B v t : ℕ) := (v/B^t)%B

/-- Correct larger types first, then the first three digits. -/
def complete (n q h K R : ℕ) (long style : Bool) (s : Stock) : ℕ × Stock :=
  let B := codeBase n
  let a := st s (pcode B) + fillerCode B n q K long
  let f := basis h long style
  let start := 2 + long.toNat
  let high := (List.range (h-start)).flatMap fun k =>
    let t := k+start
    units R (target n q t - digit B a t) (f t)
  let low := if long then [0,1,2] else [1]
  let pre := high ++ low.map (fun t => (2*R,(f t).2))
  let b := a + st pre (pcode B)
  let z0 := target n q 0 - digit B b 0
  let u := target n q 1
  let v := target n q 2
  let x := digit B b 1
  let y := digit B b 2
  if long then
    (0,units R z0 (f 0) ++ units R (u+v-(x+y)) (f 1) ++
      units R (u+2*v-(x+2*y)) (f 2) ++ high ++ s)
  else
    (z0,units R (u-x) (f 1) ++ high ++ s)

def capacity (n q h K R : ℕ) (long : Bool) (k : ℕ) : ℕ :=
  source n q K long k - if k=h+6 then 2*R*(h-1+long.toNat) else 0

def build (n m q h K bit : ℕ) (long style : Bool) (s : Program) : ℕ × Stock :=
  let R := chooseFast n m / 2^bit
  complete n q h K R long style (decode h K (capacity n q h K R long) 1 s)

def verify (n m q h K bit : ℕ) (long style : Bool) (s : Program) : Bool :=
  let data := build n m q h K bit long style s
  check n m q h K data.1 long style data.2

theorem run (n m q h K bit : ℕ) (long style : Bool) (s : Program)
    (hc : verify n m q h K bit long style s = true) : Solved n :=
  checked n m q h K _ long style _ hc

end Furedi.Outer.FiniteTable
