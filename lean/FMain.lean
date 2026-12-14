import FCut
import RndAssign
import UCells
import USchedule
import URoute
import UFinish

/-!
# Füredi's equitable decomposition for all sufficiently large dimensions

The prescribed count lies between the width and half the lattice size.
No divisibility, parity or congruence hypothesis is imposed.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi

theorem realize {n k : ℕ} {a : ℕ → ℕ → ℕ}
    (hn : 2^320 ≤ n) (lo : k ≤ n+1) (D : Layout n k a) :
    Nonempty (Cells n k a) := by
  obtain ⟨M⟩ := assignment hn lo D
  exact M.cells_of_adjacent D (fun _ hr _ _ hA hB hna hnb =>
    safe_shadow hn hr (M.piece_subset hr.lt.le hA) (M.piece_subset hr.lt hB) hna hnb
      (M.piece_ratio hn D hr.lt.le hA hna).1 (M.piece_ratio hn D hr.lt hB hnb).1
      (M.safe _ hr _ _ hA hB hna hnb))

/-- Exactly M(n) chains, with the first 2^n mod M(n) chains one point longer. -/
theorem exact_uniform [Target] (n : ℕ) (hn : 2^320 ≤ n) (mass : 2*M n ≤ 2^n) : Uniform n := by
  obtain ⟨k,hk,lo,hi,a,g,D⟩ := schedule hn mass
  obtain ⟨B⟩ := realize hn (Rnd.column_bound lo) D.toLayout
  obtain ⟨R⟩ := route hk lo hi D B
  exact finish hk lo hi R

end Furedi
