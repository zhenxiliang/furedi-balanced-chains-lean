import DetSize
import DetOverlap
import ProbBase

/-!
# Expectations of the local counts under an independent law
Each queried slot has its prescribed rank. Distinct slots are distinct
vertices even when both original endpoints are also in the template.
-/
namespace Furedi.Det
open BooleanExtensions Finset TestRounding
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {d : Path n} {F : Finset (Path n)}
  {L : Finset Letter} {a : Slot} {T : Finset Slot} {x : Cube n}
  {ρ : Cube n → ℝ}

def target (T : Finset Slot) (p q : ℝ) : ℝ :=
  p^(T.filter isLow).card * q^(T.filter fun t => ¬ isLow t).card

theorem target_inner (p q : ℝ) : target inner p q = weight p q := by
  have hh : (inner.filter fun t => ¬isLow t).card = 5 := by decide +kernel
  rw [target,inner_card.2,hh,weight]

theorem target_other (p q : ℝ) (j : Step) (b : Fin 3) :
    target (other j b) p q = weight p q * bonus p q b := by
  have hh : ∀ j b, ((other j b).filter fun t => ¬isLow t).card =
      if b = 2 then 6 else 5 := by decide +kernel
  unfold target weight bonus
  rw [(other_card j b).2,hh]
  by_cases h : b = 1
  · subst b
    simp [show (1 : Fin 3) ≠ 2 by decide]
    ring
  · by_cases h' : b = 2 <;> simp [h,h']
    ring

section Weights

variable (hp' : ∀ v ∈ lev n r, ρ v = p) (hq' : ∀ v ∈ lev n (r+1), ρ v = q)
include hp' hq'

theorem vertex_rate (hd : d ∈ paths n r) (t : Slot) :
    ρ (loc d t) = if isLow t then p else q := by
  split
  · apply hp'
    simp only [in_lev,loc_card hd,if_pos ‹isLow t›]
  · apply hq'
    simp only [in_lev,loc_card hd,if_neg ‹¬isLow t›]

theorem query_rate (hd : d ∈ paths n r) (T : Finset Slot) :
    ∏ v ∈ query T d, ρ v = target T p q := by
  rw [query,prod_image (fun _ _ _ _ h => loc_injective hd h)]
  simp only [vertex_rate hp' hq' hd, prod_ite (fun _ => p) (fun _ => q),prod_const,target]

theorem query_lower (hp : eta n ≤ p) (hq : eta n ≤ q)
    (hd : d ∈ paths n r) (T : Finset Slot) : ∀ v ∈ query T d, eta n ≤ ρ v := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  rw [vertex_rate hp' hq' hd]
  split <;> assumption

end Weights

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem counted_filter (F : Finset (Path n)) (T : Finset Slot)
    (A : Cube n → X → Prop) (c : Cube n → X) :
    counted F T (univ.filter fun v => A v (c v)) =
      ((F.filter fun d => ∀ v ∈ query T d, A v (c v)).card:ℝ) := by
  unfold counted
  congr 2
  apply filter_congr
  intro d _
  simp [ok]

/-- A finite union bound stated directly for failure of simultaneous tests. -/
theorem prob_all {I : Type} (μ : Law X) (s : Finset I) (B : I → X → Prop)
    {y : ℝ} (h : ∀ i ∈ s, μ.prob (fun c => ¬ B i c) ≤ y) :
    μ.prob (fun c => ¬ ∀ i ∈ s, B i c) ≤ s.card * y := by
  induction s using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert i s hi ih =>
    have h₁ := h _ (mem_insert_self _ _)
    have h₂ := ih fun j hj => h _ (mem_insert_of_mem hj)
    rw [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply le_trans _ (add_le_add h₁ h₂)
    apply le_trans _ (μ.prob_union _ _)
    apply μ.prob_le
    intro c hc
    exact not_and_or.mp (by simpa only [forall_mem_insert] using hc)

theorem prob_univ {I : Type} [Fintype I] (μ : Law X) (B : I → X → Prop)
    {y : ℝ} (h : ∀ i, μ.prob (fun c => ¬ B i c) ≤ y) :
    μ.prob (fun c => ¬ ∀ i, B i c) ≤ Fintype.card I * y := by
  simpa only [mem_univ,forall_true_left,card_univ] using prob_all μ univ B (fun i _ => h i)

end
end Furedi.Det
