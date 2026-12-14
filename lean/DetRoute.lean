import DetCongest

/-!
# Weighted comparison of variations
The direct contribution has constant 6. The eleven-step contribution
has constant 66·2^9. Both fit into the stated comparison with 2^16.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)}

theorem long_bound (hn : 0 < (n:ℝ)) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ x, GoodAt r p q S x) (u : Cube n → ℝ) :
    (∑ z ∈ longPairs r S, cost p q S u z) ≤
      (66*2^9*(n:ℝ)^2) * ∑ w ∈ edges n r, energy S u w := by
  have hb : 0 < (n:ℝ)^4 * weight p q / 2^9 := by unfold weight; positivity
  apply le_of_mul_le_mul_left _ hb
  apply ((through_pairs hp hq h u).trans (all_carriers hp hq h u)).trans
  exact le_of_eq (by ring)

/-- Total variation between selected proxies, with the two endpoint
weights included. The bound is uniform in the chosen test function. -/
theorem weighted (hn : 2^320 ≤ n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (h : ∀ x, GoodAt r p q S x) (u : Cube n → ℝ) :
    (∑ xy ∈ edges n r, (1 + mark S xy.1 / p + mark S xy.2 / q) *
      ∑ a ∈ upper r xy.1 ∩ S, ∑ b ∈ lower r xy.2 ∩ S, |u a - u b|) ≤
    2^16 * (n:ℝ)^2 * ∑ xy ∈ edges n r, mark S xy.1 * mark S xy.2 * |u xy.1 - u xy.2| := by
  have hp0 := (U.Big.e_pos hn).trans_le hp
  have hq0 := (U.Big.e_pos hn).trans_le hq
  have hu := long_bound (U.Big.pos hn) hp0 hq0 h u
  have hd := direct_bound hn hp hq r S u
  rw [← proxy_sum,← sum_filter_add_sum_filter_not _ (GoodQuad r)]
  apply (add_le_add hu hd).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    norm_num
  · exact sum_nonneg fun w _ => energy_nn S u w

end
end Furedi.Det
