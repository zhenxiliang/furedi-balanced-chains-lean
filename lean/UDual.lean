import UCells

/-! Cut test for normalized shadows. On the union of a set with its
upper shadow every selected edge is monotone for the test function. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.U

variable {n r : ℕ} {A B T V : Finset (Cube n)}

/-- Separate the signed demand from the variation of the initial loads. -/
lemma error_pair (hr : r < n) (b f : Cube n → ℝ) :
    (∑ x ∈ nodes n r, deg r x * error r b x * f x) =
      (∑ x ∈ lev n r, deg r x * b x * f x) -
      (∑ y ∈ lev n (r+1), deg r y * b y * f y) +
      ∑ e ∈ edges n r, b e.1 * b e.2 * (f e.2 - f e.1) := by
  have h (x : Cube n) (hx : x ∈ nodes n r) :
      deg r x * error r b x * f x = -(deg r x * factor r b x * f x) +
        ∑ y ∈ near r x, factor r b x * b y * f x := by
    have he := smooth_weight hr hx 0 b
    simp only [smooth_zero] at he
    rw [error,← sum_mul,← mul_sum,← he]
    ring
  rw [sum_congr rfl h,sum_add_distrib,directed_sum r (fun x y => factor r b x*b y*f x)]
  congr 1
  · rw [nodes,sum_union (separate _ _),sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl ?_
      intro x hx
      rw [factor,if_pos (in_lev.mp hx)]
      ring
    · refine sum_congr rfl ?_
      intro y hy
      rw [factor,if_neg (by have := in_lev.mp hy; omega : ¬y.card=r)]
  · refine sum_congr rfl ?_
    intro e he
    obtain ⟨h1,h2,_⟩ := in_edges.mp he
    rw [factor,if_pos h1,factor,if_neg (by omega : ¬e.2.card=r)]
    ring

lemma amp_mass (hr : r < n) (ha : A ⊆ lev n r) (hb : B ⊆ lev n (r+1))
    (hna : A.Nonempty) (hnb : B.Nonempty) (ht : T ⊆ A) (hv : V ⊆ B) :
    let b := ampl r (ratio A r) (ratio B (r+1)) (A ∪ B)
    let f := mark (T ∪ V)
    (∑ x ∈ lev n r, deg r x * b x * f x) =
        ((edges n r).card:ℝ) * T.card / A.card ∧
    (∑ y ∈ lev n (r+1), deg r y * b y * f y) =
        ((edges n r).card:ℝ) * V.card / B.card := by
  dsimp only
  have hna' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hna)
  have hnb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hnb)
  have hp : 0 < (n.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr.le)
  have hq : 0 < (n.choose (r+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  constructor
  · calc
      _ = ∑ x ∈ lev n r, if x ∈ T then (↑(n-r):ℝ)/ratio A r else 0 := by
        refine sum_congr rfl ?_
        intro x hx
        have hvx : x ∉ V := fun h => disjoint_left.mp (separate _ _) hx (hb (hv h))
        rw [deg_left (in_lev.mp hx),ampl_left (in_lev.mp hx)]
        by_cases htx : x ∈ T
        · simp [mark,htx,ht htx,div_eq_mul_inv]
        · simp [mark,htx,hvx]
      _ = _ := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ht.trans ha),sum_const,
          nsmul_eq_mul,ratio,edge_card_left,Nat.cast_mul]
        field_simp; ring
  · calc
      _ = ∑ y ∈ lev n (r+1), if y ∈ V then (↑(r+1):ℝ)/ratio B (r+1) else 0 := by
        refine sum_congr rfl ?_
        intro y hy
        have hty : y ∉ T := fun h => disjoint_left.mp (separate _ _) (ha (ht h)) hy
        rw [deg_right (in_lev.mp hy),ampl_right (in_lev.mp hy)]
        by_cases hvy : y ∈ V
        · simp [mark,hvy,hv hvy,div_eq_mul_inv]
        · simp [mark,hvy,hty]
      _ = _ := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hv.trans hb),sum_const,
          nsmul_eq_mul,ratio,edge_card_right,Nat.cast_mul]
        field_simp; ring

lemma zero_error (hr : r < n) (ha : A ⊆ lev n r) (hb : B ⊆ lev n (r+1))
    (hna : A.Nonempty) (hnb : B.Nonempty) :
    (∑ x ∈ nodes n r, deg r x * error r (ampl r (ratio A r) (ratio B (r+1)) (A ∪ B)) x) = 0 := by
  let b := ampl r (ratio A r) (ratio B (r+1)) (A ∪ B)
  have h := error_pair hr b (mark (A ∪ B))
  have h1 (x : Cube n) (hx : x ∈ nodes n r) :
      deg r x * error r b x * mark (A ∪ B) x = deg r x * error r b x := by
    by_cases he : x ∈ A ∪ B
    · rw [mark,if_pos he,mul_one]
    have hz : b x = 0 := by simp [b,ampl,hx,mark,he]
    simp [error,factor,hz]
  have h2 (e : Cube n × Cube n) (he : e ∈ edges n r) :
      b e.1 * b e.2 * (mark (A ∪ B) e.2 - mark (A ∪ B) e.1) = 0 := by
    obtain ⟨hl,hr,_⟩ := in_edges.mp he
    unfold b
    rw [ampl_left hl,ampl_right hr]
    unfold mark
    split_ifs <;> ring
  obtain ⟨h3,h4⟩ := amp_mass hr ha hb hna hnb (Subset.refl A) (Subset.refl B)
  have hna' : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hna) : (0:ℝ) < A.card).ne'
  have hnb' : (B.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hnb) : (0:ℝ) < B.card).ne'
  unfold b at h h1 h2
  rw [sum_congr rfl h1,h3,h4,sum_eq_zero h2,mul_div_cancel_right₀ _ hna',
    mul_div_cancel_right₀ _ hnb',sub_self,zero_add] at h
  exact h

lemma shadow_of_variation (hr : r < n) (ha : A ⊆ lev n r) (hb : B ⊆ lev n (r+1))
    (hna : A.Nonempty) (hnb : B.Nonempty)
    (dual : ∀ f : Cube n → ℝ,
      (∑ x ∈ nodes n r, deg r x * error r (ampl r (ratio A r) (ratio B (r+1)) (A ∪ B)) x * f x) ≤
      (∑ e ∈ edges n r, mark (A ∪ B) e.1 * mark (A ∪ B) e.2 * |f e.1 - f e.2|) /
        (ratio A r * ratio B (r+1))) : Shadow A B := by
  intro T hT
  let V := B.filter (fun y => ∃ x ∈ T, x ⊂ y)
  have hv : V ⊆ B := filter_subset _ _
  let b := ampl r (ratio A r) (ratio B (r+1)) (A ∪ B)
  let f := mark (T ∪ V)
  have he (e : Cube n × Cube n) (he : e ∈ edges n r) :
      b e.1 * b e.2 * (f e.2 - f e.1) =
      mark (A ∪ B) e.1 * mark (A ∪ B) e.2 * |f e.1-f e.2| /
        (ratio A r * ratio B (r+1)) := by
    obtain ⟨h1,h2,h3⟩ := in_edges.mp he
    unfold b
    rw [ampl_left h1,ampl_right h2,div_mul_div_comm,div_mul_eq_mul_div]
    by_cases hx : e.1 ∈ A ∪ B
    · by_cases hy : e.2 ∈ A ∪ B
      · have hyb : e.2 ∈ B := (mem_union.mp hy).resolve_left
          (by intro h; have := in_lev.mp (ha h); omega)
        have hmono : f e.1 ≤ f e.2 := by
          unfold f mark
          by_cases h : e.1 ∈ T ∪ V
          · have htx := (mem_union.mp h).resolve_right
              (by intro hvx; have := in_lev.mp (hb (hv hvx)); omega)
            have hne : e.1 ≠ e.2 := by intro e1; rw [e1] at h1; omega
            have hyv : e.2 ∈ V := mem_filter.mpr
              ⟨hyb,e.1,htx,Finset.ssubset_iff_subset_ne.mpr ⟨h3,hne⟩⟩
            rw [if_pos h,if_pos (mem_union_right T hyv)]
          · rw [if_neg h]
            split <;> norm_num
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hmono)]
      · rw [show mark (A ∪ B) e.2 = 0 from if_neg hy]
        ring
    · rw [show mark (A ∪ B) e.1 = 0 from if_neg hx]
      ring
  obtain ⟨h1,h2⟩ := amp_mass hr ha hb hna hnb hT hv
  have ht := dual f
  unfold b f at he
  unfold f at ht
  rw [error_pair hr,h1,h2,sum_congr rfl he,← sum_div] at ht
  have hna' : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr hna)
  have hnb' : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hnb)
  have hp : (0:ℝ) < (edges n r).card := Nat.cast_pos.mpr (edge_pos hr)
  have hfrac : (T.card:ℝ) / A.card ≤ (V.card:ℝ) / B.card := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_div_assoc,← mul_div_assoc]
    linarith only [ht]
  have hcross := (div_le_div_iff₀ hna' hnb').mp hfrac
  rw [mul_comm (V.card:ℝ)] at hcross
  exact_mod_cast hcross

end Furedi.U
