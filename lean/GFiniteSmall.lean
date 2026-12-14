import GFiniteCert

/-!
# Small dimensions by explicit chains

Data from Robert Barritz, CC0 certificate tables in the V2 baseline of
https://doi.org/10.5281/zenodo.25129879, through48/certificates/chains_*.json.
The rows are sorted by decreasing length. Lean checks all masks.
-/
namespace Furedi

theorem balancedMin_0 : BalancedMin 0 := by
  apply Explicit.balanced
    [[0]]
  decide +kernel

theorem balancedMin_1 : BalancedMin 1 := by
  apply Explicit.balanced
    [[0,1]]
  decide +kernel

theorem balancedMin_3 : BalancedMin 3 := by
  apply Explicit.balanced
    [[0,1,3],[2,6,7],[4,5]]
  decide +kernel

theorem balancedMin_5 : BalancedMin 5 := by
  apply Explicit.balanced
    [[0,1,3,7],[5,13,15,31],[8,9,11],[16,17,19],
    [2,6,14],[10,26,30],[18,22,23],[12,28,29],
    [4,20,21],[24,25,27]]
  decide +kernel

theorem balancedMin_7 : BalancedMin 7 := by
  apply Explicit.balanced
    [[0,7,15,31],[1,11,27,59],[2,19,23,55],[3,35,39,47],
    [64,67,71,79],[4,13,29,61],[5,21,53,63],[32,37,45,109],
    [65,69,77,95],[8,25,57,121],[9,41,43,111],[72,73,75,123],
    [16,49,51,119],[17,81,83,127],[6,14,30,62],[18,22,54,118],
    [34,38,46,110],[66,70,78,94],[10,26,58,122],[40,42,106,126],
    [12,28,60,124],[36,44,108,125],[20,52,116,117],[33,97,99],
    [74,90,91],[48,50,114],[80,82,86],[96,98,102],
    [68,76,92],[84,85,87],[100,101,103],[24,56,120],
    [88,89,93],[104,105,107],[112,113,115]]
  decide +kernel

theorem balancedMin_le_eight {n : ℕ} (h : n ≤ 8) : BalancedMin n := by
  interval_cases n
  · exact balancedMin_0
  · exact balancedMin_1
  · exact BalancedMin.even (t := 0) balancedMin_1
  · exact balancedMin_3
  · exact BalancedMin.even (t := 1) balancedMin_3
  · exact balancedMin_5
  · exact BalancedMin.even (t := 2) balancedMin_5
  · exact balancedMin_7
  · exact BalancedMin.even (t := 3) balancedMin_7

end Furedi
