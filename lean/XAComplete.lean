import XACompact
import XSData
import FTComplete
import XAScore53
import XAScore61
import XAScore69
import XAScore77
import XAScore85
import XAScore93
import XAScore101
import XAScore109
import XAScore117

/-! # Direct extension from dimension 53 through dimension 4201. -/
namespace Furedi.Outer
open Finset FiniteTable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {n m q : ℕ}

theorem ValidSmall.solved (v : ValidSmall n m q) (b : CardTest n m q) : Solved n := by
  cases v with
  | of_tickets d f => exact Solved.of_central d.odd (d.central b f)

theorem boundByHalf {m : ℕ} (lo : 26≤m) (hi : m≤59) :
    CardTest (2*m+1) m (shortBase (2*m+1)) := by
  interval_cases m
  · exact bound53
  · exact bound55
  · exact bound57
  · exact bound59
  · exact bound61
  · exact bound63
  · exact bound65
  · exact bound67
  · exact bound69
  · exact bound71
  · exact bound73
  · exact bound75
  · exact bound77
  · exact bound79
  · exact bound81
  · exact bound83
  · exact bound85
  · exact bound87
  · exact bound89
  · exact bound91
  · exact bound93
  · exact bound95
  · exact bound97
  · exact bound99
  · exact bound101
  · exact bound103
  · exact bound105
  · exact bound107
  · exact bound109
  · exact bound111
  · exact bound113
  · exact bound115
  · exact bound117
  · exact bound119

theorem extend_by_half (l : 26≤m) (u : m≤2100) : Solved (2*m+1) := by
  rcases le_or_gt m 59 with z|z
  · exact (smallByHalf l z).solved (boundByHalf l z)
  exact all_by_half z u

theorem extend_low (lo : 53≤n) (hi : n≤4201) (odd : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have v := (extend_by_half (m:=m) (by omega) (by omega)).2
  rw [←odd,show n/2=m by omega] at v
  exact v π hπ

end Furedi.Outer

