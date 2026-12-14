import NCSwitch

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

def plain (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω:ℝ)⁻¹
  nn _ := by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'

lemma plain_eq [Nonempty Ω] (P : Ω → Prop) :
    (plain Ω).prob P = ((univ.filter P).card:ℝ) / Fintype.card Ω := by
  simp [Law.prob,Law.avg,plain,←sum_filter,mul_ite,div_eq_mul_inv]

lemma rearrange [Nonempty Ω] {A B C D : Ω → Prop} {f : Ω × Ω → Ω × Ω}
    (h : Function.Involutive f)
    (g : ∀ a b, A a → B b → C (f (a,b)).1 ∧ D (f (a,b)).2) :
    (plain Ω).prob A * (plain Ω).prob B ≤ (plain Ω).prob C * (plain Ω).prob D := by
  have t : ((univ.filter A) ×ˢ (univ.filter B)).card ≤
      ((univ.filter C) ×ˢ (univ.filter D)).card := by
    refine card_le_card_of_injOn f ?_ h.injective.injOn
    rintro ⟨a,b⟩ i
    simp only [mem_product,mem_filter,mem_univ,true_and] at i ⊢
    exact g _ _ i.1 i.2
  rw [card_product,card_product] at t
  rw [plain_eq,plain_eq,plain_eq,plain_eq,div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast t

lemma split_event (μ : Law Ω) (A B : Ω → Prop) :
    μ.prob (fun o => A o ∧ B o) + μ.prob (fun o => ¬A o ∧ B o) = μ.prob B := by
  rw [add_comm];exact μ.prob_diff A B

lemma prob_flip (μ : Law Ω) (A : Ω → Prop) :
    μ.prob (fun o => ¬A o) = 1 - μ.prob A := by
  have e := μ.prob_diff A (fun _ => True)
  simp only [and_true] at e
  rw [show μ.prob (fun _ => True) = 1 by simp [Law.prob]] at e
  exact eq_sub_of_add_eq e

lemma prob_const (μ : Law Ω) : μ.prob (fun _ => True) = 1 := by simp [Law.prob]

lemma marginal (μ : Law Ω) (Z : Ω → α → Prop) (p : ℝ)
    (s : Finset α) (eq : ∀ i∈s, μ.prob (fun w => Z w i) = p)
    (step : ∀ T⊆s, ∀ i∈s,i∉T →
      μ.prob (fun w => Z w i ∧ allHit Z T w) ≤ p * μ.prob (allHit Z T)) :
    ∀ T⊆s, μ.prob (allHit Z T) ≤ p^T.card := by
  intro T sub
  induction T using Finset.induction_on with
  | empty => simp [allHit,Law.prob]
  | @insert i T hi ih =>
    have e : allHit Z (insert i T) = fun w => Z w i ∧ allHit Z T w := by
      funext w; simp [allHit]
    have si := sub (mem_insert_self i T)
    have q : T ⊆ s := (subset_insert _ _).trans sub
    rw [e,card_insert_of_not_mem hi,pow_succ']
    have p0 : 0≤p := (μ.prob_nn _).trans_eq (eq i si)
    exact (step T q i si hi).trans (mul_le_mul_of_nonneg_left (ih q) p0)

end
end Furedi.Concentration
