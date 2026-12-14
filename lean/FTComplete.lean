import FTSmall
import FTSpan279
import FTSpan679
import FTSpan1079
import FTSpan1479
import FTSpan1879
import FTSpan2279
import FTSpan2679
import FTSpan3079
import FTSpan3479
import FTSpan3879

/-!
# The finite interval from dimension 121 through dimension 4202

For every odd n in the interval the construction works for an arbitrary
prescribed inclusion matching of the two middle ranks. The next, even
dimension follows by doubling each chain partition along a new coordinate.
-/
namespace Furedi.Outer.FiniteTable
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem all_by_half {m : ℕ} (lo : 60 ≤ m) (hi : m ≤ 2100) :
    Solved (2*m+1) := by
  by_cases c : m ≤ 138
  · exact small_by_half lo c
  by_cases c279 : m ≤ 338
  · exact span279 (by omega) c279
  by_cases c679 : m ≤ 538
  · exact span679 (by omega) c679
  by_cases c1079 : m ≤ 738
  · exact span1079 (by omega) c1079
  by_cases c1479 : m ≤ 938
  · exact span1479 (by omega) c1479
  by_cases c1879 : m ≤ 1138
  · exact span1879 (by omega) c1879
  by_cases c2279 : m ≤ 1338
  · exact span2279 (by omega) c2279
  by_cases c2679 : m ≤ 1538
  · exact span2679 (by omega) c2679
  by_cases c3079 : m ≤ 1738
  · exact span3079 (by omega) c3079
  by_cases c3479 : m ≤ 1938
  · exact span3479 (by omega) c3479
  exact span3879 (by omega) hi

theorem all_odd {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4201) (odd : n%2 = 1) :
    Solved n := by
  have a := all_by_half (m:=n/2) (by omega) (by omega)
  rwa [show 2*(n/2)+1=n by omega] at a

theorem all_prescribed {n m : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4201) (hn : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have a := (all_odd lo hi (by omega)).2
  rw [show n/2=m by omega] at a
  exact a π hπ

theorem all_minimum {n : ℕ} (lo : 121 ≤ n) (hi : n ≤ 4202) : BalancedMin n := by
  rcases Nat.mod_two_eq_zero_or_one n with e|e
  · have a := (all_odd (n:=n-1) (by omega) (by omega) (by omega)).minimum
    rw [show n-1 = 2*(n/2-1)+1 by omega] at a
    have b := BalancedMin.even a
    rwa [show 2*(n/2-1)+2=n by omega] at b
  exact (all_odd lo (by omega) e).minimum

end Furedi.Outer.FiniteTable
