import NCCombine

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {R D A L : Type} [Fintype R] [Fintype D] [Fintype L] [Fintype A]

variable {Ξ : Type} [Fintype Ξ] {ν : Law Ξ}

def combo (f : Ω → L → A) (e : R ≃ L ⊕ D) (o : Ω × Equiv.Perm D) (x : R) : A ⊕ D :=
  Sum.map (f o.1) (o.2 : D → D) (e x)

omit [Fintype Ω] [Fintype R] [Fintype D] [Fintype L] [Fintype A] in
lemma split_all (f : Ω → L → A) (e : R ≃ L ⊕ D) (T : Finset (A ⊕ D)) (U : Finset R) :
    allHit (tagged T (combo f e)) U =
      fun o => allHit (tagged T.toLeft f) (U.map e.toEmbedding).toLeft o.1 ∧
        allHit (tagged T.toRight (fun σ : Equiv.Perm D => σ)) (U.map e.toEmbedding).toRight o.2 := by
  funext o
  have h := both_parts (U:=U.map e.toEmbedding)
    (fun x => Sum.map (f o.1) (o.2 : D → D) x ∈ T)
  simp only [forall_mem_map,Equiv.toEmbedding_apply,Sum.map_inl,Sum.map_inr] at h
  simpa only [allHit,tagged,combo,mem_toLeft,mem_toRight] using propext h

omit [Fintype R] in
lemma product_bound {f : Ω → L → A} (h : Labels μ f) (e : R ≃ L ⊕ D)
    (T : Finset (A ⊕ D)) (U : Finset R) :
    (together μ (plain (Equiv.Perm D))).prob (allHit (tagged T (combo f e)) U) ≤
      ∏ x∈U, Sum.elim (fun _ => freq T.toLeft) (fun _ => freq T.toRight) (e x) := by
  let v := U.map e.toEmbedding
  have upper := (h T.toLeft).up v.toLeft (subset_univ _)
  have lower := (copy_labels (Equiv.refl D) T.toRight).up v.toRight (subset_univ _)
  rw [split_all,prob_product]
  refine (mul_le_mul upper lower (Law.prob_nn _ _) (pow_nonneg (freq_nn _) _)).trans_eq ?_
  rw [parts_mass]
  exact prod_map U e.toEmbedding _

lemma combo_mean [Nonempty R] (e : R ≃ L ⊕ D) (d : A ≃ L) (T : Finset (A ⊕ D)) :
    (Fintype.card L:ℝ)/Fintype.card R * freq T.toLeft +
      (1-(Fintype.card L:ℝ)/Fintype.card R)*freq T.toRight = freq T := by
  have c := Fintype.card_congr d
  have s : Fintype.card R = Fintype.card L + Fintype.card D := by
    rw [Fintype.card_congr e,Fintype.card_sum]
  have p : (0:ℝ)<Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have d1 : (Fintype.card L:ℝ)*freq T.toLeft = T.toLeft.card := by
    rw [←c];exact scale_freq _
  have d2 := scale_freq T.toRight
  have d3 := scale_freq T
  rw [Fintype.card_sum,c,←s] at d3
  have h : (T.toLeft.card:ℝ) + T.toRight.card = T.card := by
    exact_mod_cast card_toLeft_add_card_toRight (u:=T)
  have k : (Fintype.card R:ℝ) = Fintype.card L + (Fintype.card D:ℝ) := by exact_mod_cast s
  apply mul_left_cancel₀ p.ne'
  rw [mul_add,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ p.ne',mul_sub,
    mul_one,mul_div_cancel₀ _ p.ne',d1,d3]
  rw [k,add_sub_cancel_left,d2,h]

end
end Furedi.Concentration
