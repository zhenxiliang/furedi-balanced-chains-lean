import NCDecay

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

/-- A bound for the probability of failure. The events need not be independent. -/
def Budget (μ : Law Ω) (P : Ω → Prop) (c : ℝ) : Prop :=
  μ.prob (fun w => ¬P w) ≤ c

variable {P Q : Ω → Prop}

lemma Budget.map (h : Budget μ P x) (e : ∀ w, P w → Q w) : Budget μ Q x :=
  le_trans (μ.prob_le fun w a b => a (e w b)) h

lemma Budget.relax (h : Budget μ P x) (le : x≤y) : Budget μ P y :=
  le_trans h le

lemma Budget.pair (h : Budget μ P x) (g : Budget μ Q y) :
    Budget μ (fun w => P w ∧ Q w) (x+y) := by
  refine le_trans (μ.prob_le ?_) ((μ.prob_union _ _).trans (add_le_add h g))
  intro w m
  exact not_and_or.mp m

lemma Budget.pure (e : ∀ w, P w) (hx : 0 ≤ x) : Budget μ P x := by
  simp [Budget,Law.prob,e,hx]

lemma Budget.obtain (h : Budget μ P x) (cap : x<1) : ∃ w,P w := by
  by_contra! e
  unfold Budget at h
  simp [Law.prob,e] at h
  exact not_le.mpr cap h

lemma collective {E : α → Ω → Prop} {cost : α → ℝ}
    (h : ∀ i ∈ s, Budget μ (E i) (cost i)) :
    Budget μ (fun w => ∀ i ∈ s,E i w) (∑ i∈s,cost i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Budget.pure (by simp) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ((h i (mem_insert_self _ _)).pair (ih fun j m =>
      h j (mem_insert_of_mem m))).map fun w z => by simpa using z

lemma repeated {E : α → Ω → Prop} (h : ∀ i ∈ s, Budget μ (E i) x) :
    Budget μ (fun w => ∀ i ∈ s,E i w) (s.card*x) := by
  simpa only [sum_const,nsmul_eq_mul] using collective (cost:=fun _ => x) h

lemma edge_count (n u : ℕ) : ((edges n u).card:ℝ) ≤ n.choose u * (n:ℝ) := by
  rw [edge_card_left]
  exact_mod_cast Nat.mul_le_mul_left (n.choose u) (Nat.sub_le n u)

lemma all_edges {S : Finset ℕ} (hu : ∀ u∈S, u<n)
    {E : ℕ → Cube n → Cube n → Ω → Prop}
    (hx : 0≤x) (h : ∀ u∈S, ∀ e∈edges n u,Budget μ (E u e.1 e.2) x) :
    Budget μ (fun w => ∀ u∈S,∀ e∈edges n u,E u e.1 e.2 w) ((2:ℝ)^n*n*x) := by
  have total : (∑ u∈S, n.choose u) ≤ 2^n := by
    have le := sum_le_sum_of_subset (f:=fun u => n.choose u)
      (show S ⊆ range (n+1) from fun u m => mem_range.mpr (Nat.lt_succ_of_lt (hu u m)))
    rwa [Nat.sum_range_choose] at le
  refine Budget.relax (collective (E:=fun u w => ∀ e∈edges n u,E u e.1 e.2 w)
    (cost:=fun u => (edges n u).card * x) (fun u m =>
      repeated (E:=fun e : Cube n × Cube n => E u e.1 e.2) (h u m))) ?_
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ hx
  refine (sum_le_sum (fun i _ => edge_count n i)).trans ?_
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast total

end
end Furedi.Concentration
