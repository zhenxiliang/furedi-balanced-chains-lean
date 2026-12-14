import DetAverage

/-!
# Comparison with the selected graph
The first estimate handles the projection to proxy averages. The second
pays for sending each endpoint's discrepancy to its own proxies.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)} {b : Cube n → ℝ}

theorem proxy_edges (hn : U.Big n) (hr : Central n r) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (hd : ∀ x, GoodAt r p q S x)
    (u : Cube n → ℝ) :
    (∑ xy ∈ edges n r, (1 + mark S xy.1 / p + mark S xy.2 / q) *
      |proxy r S u xy.1 - proxy r S u xy.2|) ≤
    2^22 / (p*q) * ∑ xy ∈ edges n r, mark S xy.1 * mark S xy.2 * |u xy.1 - u xy.2| := by
  have hp0 := hn.e_pos.trans_le hp
  have hq0 := hn.e_pos.trans_le hq
  have hn0 := hn.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2*p*q/64)
  apply le_trans _ ((weighted hn hp hq hd u).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro e he
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (proxy_edge hr hp0 hq0 hb hg he u)
      (charge_nn hp0 hq0 S e)
  rw [← mul_assoc]
  apply le_of_eq
  apply congrArg (· * _)
  field_simp
  ring

private theorem star_energy (S : Finset (Cube n)) (r : ℕ) (u : Cube n → ℝ) (x : Cube n) :
    (∑ y ∈ near r x, energy S u (x,y)) =
      mark S x * ∑ y ∈ near r x ∩ S, |u x - u y| := by
  rw [← filter_mem_eq_inter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hy : y ∈ S <;> simp [energy,mark,hy]

private theorem point_correction (hr : Central n r) (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (u : Cube n → ℝ) {x : Cube n} (hx : x ∈ nodes n r) :
    |deg r x * error r b x * (u x - proxy r S u x)| ≤
      2*tiny/(p*q) * ∑ y ∈ near r x, energy S u (x,y) := by
  have h₁ := slot_pos hp hq r x
  have h₂ := slot_pos hq hp r x
  have hm := mark_nn S x
  have hd := deg_pos hr.lt hx
  have ht := tiny_pos
  have hb' : 0 ≤ b x := (hb x hx).symm ▸ div_nonneg hm h₁.le
  have hf : |factor r b x| = b x := by
    unfold factor
    split <;> simp [abs_of_nonneg hb']
  have he : |error r b x| ≤ (mark S x / slot r p q x) * tiny := by
    rw [error,abs_mul,hf,← hb _ hx]
    exact mul_le_mul_of_nonneg_left (hg x hx).1 hb'
  have hc := proxy_count hr hp hq hb hg hx
  have hs : 0 < ((near r x ∩ S).card:ℝ) := lt_of_lt_of_le (by positivity) hc
  have ha : deg r x * slot r q p x / 2 * |u x - proxy r S u x| ≤
      ∑ y ∈ near r x ∩ S, |u x - u y| :=
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (average_single hs u x)
  rw [abs_mul,abs_mul,abs_of_pos hd,star_energy]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hd.le) (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hm) (by positivity))
  rw [← slot_swap r p q x]
  exact le_of_eq (by field_simp; ring)

theorem proxy_correction (hn : U.Big n) (hr : Central n r) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (u : Cube n → ℝ) :
    |∑ x ∈ nodes n r, deg r x * error r b x * (u x - proxy r S u x)| ≤
    4*tiny / (p*q) * ∑ xy ∈ edges n r, mark S xy.1 * mark S xy.2 * |u xy.1 - u xy.2| := by
  have hp0 := hn.e_pos.trans_le hp
  have hq0 := hn.e_pos.trans_le hq
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun x hx => point_correction hr hp0 hq0 hb hg u hx).trans
  rw [←mul_sum,directed_sum r (fun x y => energy S u (x,y))]
  have hs (x y : Cube n) : energy S u (y,x) = energy S u (x,y) := by
    simp only [energy,abs_sub_comm (u y) (u x),mul_comm (mark S y) (mark S x)]
  simp only [hs _ _,sum_add_distrib]
  exact le_of_eq (by unfold energy; ring)

end
end Furedi.Det
