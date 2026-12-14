import NCAdjacent

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma uniformly {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    (e : Equiv.Perm Ω) (h : ∀ a, P a ↔ Q (e a)) :
    (plain Ω).prob P = (plain Ω).prob Q := by
  unfold Law.prob Law.avg
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  simp only [plain,h a]

lemma product_sum {P : Ω → Prop} (μ : Law Ω) (Z : Ω → α → Prop) (U : Finset α)
    (c : ℝ) (fixed : ∀ w, mass Z U w = c) :
    (∑ i∈U, μ.prob (fun w => Z w i ∧ P w)) = c*μ.prob P := by
  change (∑ i∈U, μ.avg (fun w => indicator (Z w i ∧ P w))) =
    c * μ.avg (fun w => indicator (P w))
  rw [←finite_sum μ U (fun i w => indicator (Z w i ∧ P w)),←Law.avg_scale]
  congr 1
  funext w
  by_cases e : P w
  · simp only [indicator,e,and_true,if_true,mul_one]
    exact fixed w
  simp [indicator,e]

lemma subexchange {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype α]
    {Z : Ω → α → Prop} (U : Finset α)
    (sy : ∀ i j, ∃ e : Equiv.Perm Ω, ∀ w k, Z w k ↔ Z (e w) (Equiv.swap i j k))
    (i : α) (hi : i∉U) (j : α) :
    (plain Ω).prob (fun w => Z w i ∧ allHit Z U w) ≤
      (plain Ω).prob (fun w => Z w j ∧ allHit Z U w) := by
  by_cases hj : j∈U
  · exact Law.prob_le _ (fun _ a => ⟨a.2 j hj,a.2⟩)
  obtain ⟨e,h⟩ := sy i j
  refine le_of_eq (uniformly _ _ e ?_)
  intro w
  have l : Z w i ↔ Z (e w) j := by simpa using h w i
  refine and_congr l ?_
  unfold allHit
  refine forall_congr' (fun k => forall_congr' (fun hk => ?_))
  have a : k≠i := by rintro rfl; contradiction
  have b : k≠j := by rintro rfl; contradiction
  simpa only [Equiv.swap_apply_of_ne_of_ne a b] using h w k

lemma plain_upper {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype α] {Z : Ω → α → Prop}
    (sy : ∀ i j, ∃ e : Equiv.Perm Ω, ∀ w k, Z w k ↔ Z (e w) (Equiv.swap i j k))
    (fixed : ∀ w,mass Z univ w= (Fintype.card α:ℝ)*p) (p0 : 0≤p) :
    ∀ T⊆univ,(plain Ω).prob (allHit Z T) ≤ p^T.card := by
  intro T _
  induction T using Finset.induction_on with
  | empty => simp [allHit,Law.prob]
  | @insert i T hi ih =>
    have e : allHit Z (insert i T) = fun w => Z w i ∧ allHit Z T w := by
      funext w; simp [allHit]
    rw [e,card_insert_of_not_mem hi,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (subset_univ _)) p0)
    have v := sum_le_sum (s:=univ) (fun j _ => subexchange T sy i hi j)
    rw [product_sum _ _ _ _ fixed,sum_const,card_univ,nsmul_eq_mul,mul_assoc] at v
    letI : Nonempty α := ⟨i⟩
    exact le_of_mul_le_mul_left v (Nat.cast_pos.mpr Fintype.card_pos)

theorem plain_cylinder {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype α] {Z : Ω → α → Prop}
    (sy : ∀ i j, ∃ e : Equiv.Perm Ω, ∀ w k, Z w k ↔ Z (e w) (Equiv.swap i j k))
    (fixed : ∀ w,mass Z univ w= (Fintype.card α:ℝ)*p) (p0 : 0≤p) (p1 : p≤1) :
    Cylinder (plain Ω) Z univ p := by
  refine ⟨p0,p1,plain_upper sy fixed p0,?_⟩
  refine plain_upper (Z:=fun w i => ¬ Z w i) ?_ ?_ (sub_nonneg.mpr p1)
  · intro i j
    obtain ⟨f,e⟩ := sy i j
    exact ⟨f,fun w k => not_congr (e w k)⟩
  intro w
  rw [opposite,card_univ,fixed,mul_sub,mul_one]

end
end Furedi.Concentration
