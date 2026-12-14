import FTPacked
import FTJumpCheck

/-! Compact storage of direct-transfer candidates. The check uses exact
counts; the ratio and pattern encoding affect only the proposed data. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}

abbrev MoveData := List (ℕ × ℕ × ℕ)

def readMoves (n m h K : ℕ) (u : MoveData) : Shifts :=
  u.map fun z => ⟨chooseFast n m * z.1 / 2^54,z.2.1,unpack h K z.2.2⟩

def movingBuild (n m q h K bit : ℕ) (long : Bool) (s : Program) (T : Shifts) : ℕ × Stock :=
  let R := chooseFast n m / 2^bit
  let c (k) := capacity n q h K R long k - debit T long k
  let orig := decode h K c 1 s
  let all := complete n q h K R long false (orig ++ jobs T)
  (all.1,all.2.take (all.2.length - (jobs T).length))

def movingVerify (n m q h K bit : ℕ) (long : Bool) (s : Program) (u : MoveData) : Bool :=
  let T := readMoves n m h K u
  let data := movingBuild n m q h K bit long s T
  movingCheck n m q h K data.1 long data.2 T

end Furedi.Outer.FiniteTable
