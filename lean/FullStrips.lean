import FurediHigh
import MISound
import PTest
import FTComplete

/-!
# Uniform partitions above the finite orbit tables

The two inputs in StripChecks are purely numerical predicates.  They
are discharged by the separate chart files and integer subdivisions.
The high case is tested once, at variable h.  The conclusion below
also keeps a prescribed central matching.
-/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Design
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

structure StripChecks : Prop where
  low : ∀ h : ℕ, 40 ≤ h → h < 400 → Middle.Confirm h
  middle : Panels.Map.Bridge 400 9999

variable {n m : ℕ}

theorem by_strips (checks : StripChecks) (h₀ : 121≤n) (odd : n=2*m+1)
    (f : ↥(lev n m) ≃ ↥(lev n (m+1))) (h : ∀ z,z.val ⊆ (f z).val) :
    Nonempty (Inner.CentralPartition f) := by
  rcases le_or_gt n 4201 with l|l
  · exact FiniteTable.all_prescribed h₀ l odd f h
  have b : 4203≤n := by omega
  have s := dimensions odd b
  have D := all_bases odd b
  rcases lt_or_ge (quotient n) 400 with u|u
  · exact Middle.solved s D u (checks.low _ s.height u) f h
  rcases le_or_gt (quotient n) 9999 with t|t
  · exact checks.middle s D u t f h
  exact Chart.high_central D t f h

theorem extended_minimum (checks : StripChecks) (h₀ : 121≤n) (odd : n=2*m+1) :
    BalancedMin n := by
  obtain ⟨f,h⟩ := Inner.central_matching odd
  obtain ⟨D⟩ := by_strips checks h₀ odd f h
  exact D.balanced odd

theorem after_120 (checks : StripChecks) (h₀ : 121≤n) : BalancedMin n := by
  rcases show n=2*(n/2)+1 ∨ n=2*(n/2-1)+2 by omega with e|e
  · exact extended_minimum checks h₀ e
  rw [e]
  exact (extended_minimum checks (by omega : 121≤2*(n/2-1)+1) rfl).even

end
end Furedi

