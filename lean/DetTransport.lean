import DetDirect

/-!
# Summing over selected routes
Apply the triangle inequality to the eleven consecutive differences.
The lower count lets us sum over all successful paths at the cost
of a common factor, without choosing any exceptional proxy pair.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)} {z : Quad n} {d : Path n}

/-- Routes whose two proxies and all ten internal vertices are selected. -/
def live (r : ℕ) (S : Finset (Cube n)) : Finset (Path n) := (paths n r).filter (ok route S)

def along (S : Finset (Cube n)) (u : Cube n → ℝ) (d : Path n) : ℝ :=
  ∑ j : Step, energy S u (via j d)

theorem live_pair (hd : d ∈ live r S) : ends d ∈ longPairs r S := by
  obtain ⟨hd,ho⟩ := mem_filter.mp hd
  have hg := end_good hd
  apply mem_filter.mpr
  refine ⟨mem_proxies.mpr ⟨hg.1,⟨hg.2.1,?_⟩,⟨hg.2.2.1,?_⟩⟩,hg⟩
  · exact ok_iff.mp ho 0 (by decide)
  · exact ok_iff.mp ho 11 (by decide)

theorem long_bottom (hz : z ∈ longPairs r S) :
    (bottomSet r z).filter (ok inner S) ⊆ (live r S).filter (fun d => ends d = z) := by
  intro d hd
  obtain ⟨hd,hok⟩ := mem_filter.mp hd
  obtain ⟨hd,hz'⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd,ok_iff.mpr ?_⟩,hz'⟩
  intro t ht
  obtain ⟨_,ha,hb⟩ := mem_proxies.mp (mem_filter.mp hz).1
  rw [← hz'] at ha hb
  by_cases h₀ : t = 0
  · subst t
    exact ha.2
  by_cases h₁ : t = 11
  · subst t
    exact hb.2
  exact ok_iff.mp hok t (mem_erase.mpr ⟨h₁,mem_erase.mpr ⟨h₀,ht⟩⟩)

private theorem telescope (f : Slot → ℝ) :
    (∑ j : Step, (f (before j) - f (after j))) = f 0 - f 11 := by
  let g : ℕ → ℝ := fun t => f (⟨t % 14,Nat.mod_lt _ (by decide)⟩ : Slot)
  have hg := sum_range_sub' g 11
  rw [← Fin.sum_univ_eq_sum_range] at hg
  apply Eq.trans _ hg
  apply sum_congr rfl
  intro j _
  have h₀ : j.val < 14 := by omega
  have h₁ : j.val+1 < 14 := by omega
  simp only [before,after,g,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁]

private theorem step_energy (hd : d ∈ live r S) (u : Cube n → ℝ) (j : Step) :
    |u (loc d (before j)) - u (loc d (after j))| = energy S u (via j d) := by
  have h := ok_iff.mp (mem_filter.mp hd).2
  obtain ⟨_,_,_,_,hl,hh⟩ := step_spec j
  rw [energy_eq u (h _ hl) (h _ hh)]
  unfold via lo hi
  split
  · rfl
  · exact abs_sub_comm _ _

theorem triangle (hd : d ∈ live r S) (u : Cube n → ℝ) :
    |u (ends d).2.1 - u (ends d).2.2| ≤ along S u d := by
  change |u (loc d 0) - u (loc d 11)| ≤ _
  rw [← telescope (fun t => u (loc d t))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_of_eq
  exact sum_congr rfl fun j _ => step_energy hd u j

theorem through_pairs (hp : 0 < p) (hq : 0 < q) (h : ∀ x, GoodAt r p q S x)
    (u : Cube n → ℝ) :
    ((n:ℝ)^4 * weight p q / 2^9) * (∑ z ∈ longPairs r S, cost p q S u z) ≤
    ∑ d ∈ live r S, charge p q S (ends d).1 * along S u d := by
  have hm : ∀ d ∈ live r S, ends d ∈ longPairs r S := fun _ hd => live_pair hd
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  apply sum_le_sum
  intro z hz
  have hg := (mem_filter.mp hz).2
  have ht : z ∈ quadsAt r z.1.1 := mem_filter.mpr ⟨mem_univ _,hg,rfl⟩
  have hb := (h z.1.1).1 _ ht hg
  have hc : (n:ℝ)^4 * weight p q / 2^9 ≤
      (((live r S).filter fun d => ends d = z).card:ℝ) := by
    exact hb.trans (Nat.cast_le.mpr (card_le_card (long_bottom hz)))
  apply (mul_le_mul_of_nonneg_right hc (cost_nn hp hq _ _ _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  rw [← he]
  exact mul_le_mul_of_nonneg_left (triangle hd u) (charge_nn hp hq _ _)

end
end Furedi.Det
