import DetTransport

/-!
# Load of a prescribed carrier
The endpoint-conditioned tests pay for the factors 1/p and 1/q in the
two weighted terms. The fixed edge's endpoints are never queried here.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)} {d : Path n} {w : Edge n} {j : Step}

def through (r : ℕ) (S : Finset (Cube n)) (w : Edge n) (j : Step) :=
  (live r S).filter fun d => via j d = w

private theorem other_ok (hd : d ∈ through r S w j) (b : Fin 3)
    (h : ∀ t ∈ extra b, loc d t ∈ S) :
    d ∈ (topSet r w j).filter (ok (other j b) S) := by
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  obtain ⟨hd,hr⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd,he⟩, ok_iff.mpr ?_⟩
  intro t ht
  rcases mem_union.mp ht with ht|ht
  · exact ok_iff.mp hr t (mem_erase.mp (mem_erase.mp ht).2).2
  · exact h t ht

private theorem tests (h : ∀ x, GoodAt r p q S x) (hw : w ∈ edges n r) (j : Step)
    (b : Fin 3) {G : Finset (Path n)} (hg : G ⊆ through r S w j)
    (he : ∀ d ∈ G, ∀ t ∈ extra b, loc d t ∈ S) :
    (G.card:ℝ) ≤ 2*(n:ℝ)^6 * (weight p q * bonus p q b) := by
  have ht : w ∈ carriersAt r w.1 := mem_filter.mpr ⟨hw,rfl⟩
  apply le_trans _ ((h w.1).2 w ht j b)
  apply Nat.cast_le.mpr
  exact card_le_card fun d hd => other_ok (hg hd) b (he d hd)

theorem carrier_bound (hp : 0 < p) (hq : 0 < q) (h : ∀ x, GoodAt r p q S x)
    (hw : w ∈ edges n r) (j : Step) :
    (∑ d ∈ through r S w j, charge p q S (ends d).1) ≤ 6*(n:ℝ)^6 * weight p q := by
  let G := through r S w j
  have h₀ : (G.card:ℝ) ≤ 2*(n:ℝ)^6 * weight p q := by
    have hu := tests h hw j 0 (Subset.refl G) (by
      intro d _ t ht
      rw [show extra 0 = ∅ by decide] at ht
      exact (not_mem_empty _ ht).elim)
    rw [show bonus p q 0 = 1 by simp [bonus,show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide], mul_one] at hu
    exact hu
  have h₁ : (((G.filter fun d => loc d 13 ∈ S).card:ℝ) / p)
      ≤ 2*(n:ℝ)^6 * weight p q := by
    rw [div_le_iff₀ hp,mul_assoc,show p = bonus p q 1 from by simp [bonus]]
    apply tests h hw j 1 (filter_subset _ G)
    intro d hd t ht
    rw [show extra 1 = {13} by decide, mem_singleton] at ht
    rw [ht]
    exact (mem_filter.mp hd).2
  have h₂ : (((G.filter fun d => loc d 12 ∈ S).card:ℝ) / q)
      ≤ 2*(n:ℝ)^6 * weight p q := by
    rw [div_le_iff₀ hq,mul_assoc,show q = bonus p q 2 from by
      simp [bonus,show (2 : Fin 3) ≠ 1 by decide]]
    apply tests h hw j 2 (filter_subset _ G)
    intro d hd t ht
    rw [show extra 2 = {12} by decide, mem_singleton] at ht
    rw [ht]
    exact (mem_filter.mp hd).2
  change (∑ d ∈ G, (1 + mark S (loc d 13) / p + mark S (loc d 12) / q)) ≤ _
  simp only [sum_add_distrib,← sum_div,mark,sum_boole,sum_const,nsmul_eq_mul,mul_one]
  linarith only [h₀,h₁,h₂]

theorem carrier_total (hp : 0 < p) (hq : 0 < q) (h : ∀ x, GoodAt r p q S x)
    (u : Cube n → ℝ) (j : Step) :
    (∑ d ∈ live r S, charge p q S (ends d).1 * energy S u (via j d)) ≤
      (6*(n:ℝ)^6 * weight p q) * ∑ w ∈ edges n r, energy S u w := by
  have hm : ∀ d ∈ live r S, via j d ∈ edges n r :=
    fun _ hd => via_mem (mem_filter.mp hd).1 j
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro w hw
  apply le_trans _ (mul_le_mul_of_nonneg_right (carrier_bound hp hq h hw j) (energy_nn S u w))
  rw [sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

theorem all_carriers (hp : 0 < p) (hq : 0 < q) (h : ∀ x, GoodAt r p q S x)
    (u : Cube n → ℝ) :
    (∑ d ∈ live r S, charge p q S (ends d).1 * along S u d) ≤
      (66*(n:ℝ)^6 * weight p q) * ∑ w ∈ edges n r, energy S u w := by
  simp only [along,mul_sum]
  rw [sum_comm]
  have hh := sum_le_sum (s := univ) (fun j _ => carrier_total hp hq h u j)
  apply hh.trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [← mul_sum]
  exact le_of_eq (by ring)

end
end Furedi.Det
