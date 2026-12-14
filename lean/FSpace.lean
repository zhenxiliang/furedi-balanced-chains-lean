import FBase
import ProbBase
namespace Furedi
open BooleanExtensions
noncomputable section
scoped instance cubeSample (n : ℕ) (X : Type) [Fintype X] : Fintype (Cube n → X) :=
  letI : DecidableEq (Cube n) := fun a b => Classical.propDecidable (a=b)
  Pi.instFintype
end
end Furedi
