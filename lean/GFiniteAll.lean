import GFiniteSmall
import GFiniteNine
import GFiniteThirtyOne
import GFiniteFortyOne
import GFiniteFiftyOne

/-!
# Uniform minimum chain partitions through dimension 52

The odd instances through seven and dimension zero use explicit masks.
The remaining odd instances use full transportation certificates.
The two-slice theorem supplies the even instances.
-/
namespace Furedi

theorem balancedMin_odd_le_51 {t : ℕ} (ht : t ≤ 25) : BalancedMin (2*t+1) := by
  interval_cases t
  · exact balancedMin_1
  · exact balancedMin_3
  · exact balancedMin_5
  · exact balancedMin_7
  · exact balancedMin_9
  · exact balancedMin_11
  · exact balancedMin_13
  · exact balancedMin_15
  · exact balancedMin_17
  · exact balancedMin_19
  · exact balancedMin_21
  · exact balancedMin_23
  · exact balancedMin_25
  · exact balancedMin_27
  · exact balancedMin_29
  · exact balancedMin_31
  · exact balancedMin_33
  · exact balancedMin_35
  · exact balancedMin_37
  · exact balancedMin_39
  · exact balancedMin_41
  · exact balancedMin_43
  · exact balancedMin_45
  · exact balancedMin_47
  · exact balancedMin_49
  · exact balancedMin_51

theorem balancedMin_le_52 {n : ℕ} (h : n ≤ 52) : BalancedMin n := by
  rcases n with _ | n
  · exact balancedMin_0
  have ht : n/2 ≤ 25 := by omega
  have hp := balancedMin_odd_le_51 ht
  rcases show n+1 = 2*(n/2)+1 ∨ n+1 = 2*(n/2)+2 by omega with h1|h2
  · exact h1.symm ▸ hp
  · exact h2.symm ▸ hp.even

/-- Only odd dimensions starting at 53 remain. -/
theorem balancedMin_iff_large_odd :
    (∀ n, BalancedMin n) ↔ ∀ t, 26 ≤ t → BalancedMin (2*t+1) := by
  refine ⟨fun h _ _ => h _, ?_⟩
  intro h n
  by_cases h₀ : n ≤ 52
  · exact balancedMin_le_52 h₀
  have ht := h ((n-1)/2) (by omega)
  rcases show n = 2*((n-1)/2)+1 ∨ n = 2*((n-1)/2)+2 by omega with h1|h2
  · exact h1.symm ▸ ht
  · exact h2.symm ▸ ht.even

end Furedi
