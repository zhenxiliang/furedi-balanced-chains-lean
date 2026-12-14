import NCLabels

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {R D A L : Type} [Fintype R] [Fintype D] [Fintype L] [Fintype A]

variable {Ξ : Type} [Fintype Ξ] {ν : Law Ξ}

def together (μ : Law Ω) (ν : Law Ξ) : Law (Ω × Ξ) where
  w p := μ.w p.1 * ν.w p.2
  nn p := mul_nonneg (μ.nn _) (ν.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,ν.total,mul_one,μ.total]

lemma together_avg (μ : Law Ω) (ν : Law Ξ) (f : Ω × Ξ → ℝ) :
    (together μ ν).avg f = μ.avg (fun a => ν.avg (fun b => f (a,b))) := by
  simp only [Law.avg,together,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma together_prob (μ : Law Ω) (ν : Law Ξ) (f : Ω × Ξ → Prop) :
    (together μ ν).prob f = μ.avg (fun a => ν.prob (fun b => f (a,b))) :=
  together_avg _ _ _

lemma average_scaled (μ : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.avg (fun a => f a * c) = μ.avg f * c := by
  simp only [Law.avg,sum_mul,mul_assoc]

lemma prob_product (μ : Law Ω) (ν : Law Ξ) (A : Ω → Prop) (B : Ξ → Prop) :
    (together μ ν).prob (fun p => A p.1 ∧ B p.2) = μ.prob A * ν.prob B := by
  rw [together_prob,show μ.prob A = μ.avg (fun w => indicator (A w)) from rfl,←average_scaled]
  apply congrArg μ.avg
  funext a
  by_cases e : A a <;> simp [e,Law.prob,indicator]

lemma law_fst (μ : Law Ω) (ν : Law Ξ) (P : Ω → Prop) :
    (together μ ν).prob (fun p => P p.1) = μ.prob P := by
  simpa [prob_const] using prob_product μ ν P (fun _ => True)

lemma law_snd (μ : Law Ω) (ν : Law Ξ) (P : Ξ → Prop) :
    (together μ ν).prob (fun p => P p.2) = ν.prob P := by
  simpa [prob_const] using prob_product μ ν (fun _ => True) P

lemma affix (h : Cylinder μ Z s p) (sub : T⊆s) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    μ.avg (fun w => ∏ i∈T,if Z w i then a else b) ≤ (p*a+(1-p)*b)^T.card := by
  rcases le_total b a with e|e
  · have eq (w i) : (if Z w i then a else b) = (a-b)*indicator (Z w i) + b := by
      by_cases t : Z w i <;> simp [t,indicator]
    simp_rw [eq]
    exact (h.product sub _ _ (sub_nonneg.mpr e) hb).trans_eq (by congr 1;ring)
  have eq (w i) : (if Z w i then a else b) = (b-a)*indicator (¬Z w i) + a := by
    by_cases t : Z w i <;> simp [t,indicator]
  simp_rw [eq]
  exact (h.complement.product sub _ _ (sub_nonneg.mpr e) ha).trans_eq (by congr 1;ring)

omit [Fintype D] [Fintype L] in
lemma both_parts {U : Finset (L ⊕ D)} (P : L ⊕ D → Prop) :
    (∀ i∈U, P i) ↔ (∀ l∈U.toLeft,P (.inl l)) ∧ (∀ d∈U.toRight,P (.inr d)) := by
  constructor
  · intro h
    exact ⟨fun _ m => h _ (mem_toLeft.mp m),fun _ m => h _ (mem_toRight.mp m)⟩
  rintro ⟨a,b⟩ (l|d) h
  · exact a l (mem_toLeft.mpr h)
  exact b d (mem_toRight.mpr h)

omit [Fintype D] [Fintype L] in
lemma parts_mass (U : Finset (L ⊕ D)) (a b : ℝ) :
    a^U.toLeft.card*b^U.toRight.card =
      ∏ t∈U,(Sum.elim (fun _ => a) (fun _ => b) t) := by
  induction U using Finset.induction_on with
  | empty =>
    have h := card_toLeft_add_card_toRight (u:=(∅ : Finset (L ⊕ D)))
    rw [card_empty] at h
    rw [show (∅ : Finset (L ⊕ D)).toLeft.card=0 by omega,
      show (∅ : Finset (L ⊕ D)).toRight.card=0 by omega]
    simp
  | @insert x U m ih =>
    rw [prod_insert m,←ih]
    rcases x with l|d
    · have h : l ∉ U.toLeft := by simpa
      simp only [toLeft_insert_inl,card_insert_of_not_mem h,toRight_insert_inl,pow_succ,
        Sum.elim_inl];ring
    have h : d ∉ U.toRight := by simpa
    simp only [toRight_insert_inr,card_insert_of_not_mem h,toLeft_insert_inr,pow_succ,
      Sum.elim_inr];ring

end
end Furedi.Concentration
