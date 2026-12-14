import FTPattern

/-!
# Kernel-evaluated certificates for local patterns

After truncation to K, the source columns are indexed by the retained
length. Shortened portions are filled with fixed tiles of types 1 and 2.
The two coefficient vectors are encoded in a base larger than every
coefficient. Soundness uses exact integer equalities throughout.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Stock := List (ℕ × Pattern)

def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseFast n k * (n-k) / (k+1)

def diff (n k : ℕ) : ℕ :=
  chooseFast n k - if k = 0 then 0 else chooseFast n (k-1)

def source (n q K : ℕ) (long : Bool) (i : ℕ) : ℕ :=
  diff n (q+1-i) + if i = K then chooseFast n (q-K-long.toNat)
    else if long && i+1 == K then diff n (q-K) else 0

def target (n q t : ℕ) : ℕ :=
  if t = 0 then chooseFast n (q+1) else diff n (q+t+1)

def poly (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f k * B^k + poly B f k

def tcode (B : ℕ) (w : Tile) : ℕ :=
  B^w.left + if w.paired then B^w.right else 0

def pcode (B : ℕ) (p : Pattern) : ℕ := (p.parts.map (tcode B)).sum

def st (s : Stock) (f : Pattern → ℕ) : ℕ := (s.map fun x => x.1*f x.2).sum

def fillerCode (B n q K : ℕ) (long : Bool) : ℕ :=
  let H := q-K
  let v := poly 1 (chooseFast n) (H+1)
  if long then
    let c := chooseFast (n-1) (H-2)
    (v+diff n H-3*c)/2*B+c*B^2
  else v*B

def testParams (n m q h K d : ℕ) (long style : Bool) : Bool :=
  121 ≤ n && n == 2*m+1 && q+h == m && 3 ≤ h &&
    43*n ≤ 100*q && 100*h^2 ≤ 49*n && d ≤ chooseFast n (q-5) &&
    (d == 0 || (!long && !style)) && 2 ≤ K && K+2 ≤ q

def testStock (h K : ℕ) (long style : Bool) (s : Stock) : Bool :=
  s.all fun x => x.2.valid h long style && 0 < x.2.extent long && x.2.extent long ≤ K

def codeBase (n : ℕ) := 2^(n+4)

def check (n m q h K d : ℕ) (long style : Bool) (s : Stock) : Bool :=
  let B := codeBase n
  testParams n m q h K d long style && testStock h K long style s &&
    st s (fun _ => 1) < B && st s (pcode 1) + fillerCode 1 n q K long + d < B &&
    st s (fun p => B^(p.extent long)) == B * poly B (fun i => source n q K long (i+1)) K &&
    st s (pcode B) + fillerCode B n q K long + d == poly B (target n q) h

end Furedi.Outer.FiniteTable
