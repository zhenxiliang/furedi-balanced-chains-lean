import HGQuantile
import RWEnvelope

/-! The two ordinary sorted couplings, with strictly preceding integer prefixes. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {A : Book n m q h long M U} {Y : Reserve h}

structure Axes (F : Flow Y A) where
  lowRod : ℕ → ℕ
  lowGoal : ℕ → ℕ
  highRod : ℕ → ℕ
  highGoal : ℕ → ℕ
  low_cell : ∀ i l, (if i < l then F.flow i l else 0) = overlap lowRod lowGoal i l
  high_cell : ∀ i l, (if l < i then F.flow i l else 0) = overlap highRod highGoal i l
  low_total : before lowRod (q+2) = before lowGoal (h+2)
  high_total : before highRod (q+2) = before highGoal (h+2)
  lowRod_end : ∀ i, q+2 ≤ i → lowRod i = 0
  highRod_end : ∀ i, q+2 ≤ i → highRod i = 0
  lowGoal_end : ∀ l, h+2 ≤ l → lowGoal l = 0
  highGoal_end : ∀ l, h+2 ≤ l → highGoal l = 0

namespace Axes
variable {F : Flow Y A} (Z : Axes F)

include Z in
theorem ordered : F.Ordered := by
  intro i l i' l' ha hb h
  obtain ⟨_,_,a,t⟩ := ha
  obtain ⟨_,_,b,u⟩ := hb
  apply overlap_order (f:=Z.highRod) (g:=Z.highGoal) _ _ h
  · rw [← Z.high_cell,if_pos t];exact a
  · rw [← Z.high_cell,if_pos u];exact b

end Axes

end Furedi.Outer.Design
