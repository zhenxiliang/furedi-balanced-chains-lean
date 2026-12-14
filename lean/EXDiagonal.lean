import EXTests

/-!
# Reindexing sums by the diagonal k = u+1-r+i

Only an injection is needed. The target range may depend on k and
need not be filled. This works both for one active rank and for
families supported on several ranks.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def diagTerm (u : ℕ) (K : Finset ℕ) (I : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)
    (r i : ℕ) : ℝ :=
  if u+1-r+i ∈ K ∧ i ∈ I (u+1-r+i) then g (u+1-r+i) i else 0

lemma diagTerm_nonneg {K : Finset ℕ} {I : ℕ → Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ k i, 0 ≤ g k i) (u r i : ℕ) :
    0 ≤ diagTerm u K I g r i := by
  unfold diagTerm
  split
  · exact hg _ _
  · exact le_rfl

theorem sum_diag {S K : Finset ℕ} {I : ℕ → Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hS : ∀ r ∈ S, r ≤ u) (hg : ∀ k i, 0 ≤ g k i) (v : ℕ) :
    (∑ r ∈ S, ∑ i ∈ range (min r v), diagTerm u K I g r i) ≤
      ∑ k ∈ K, ∑ i ∈ I k, g k i := by
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨u+1-p.1+p.2,p.2⟩
  let T := S.sigma (fun r => range (min r v))
  let R := T.filter fun p => u+1-p.1+p.2 ∈ K ∧ p.2 ∈ I (u+1-p.1+p.2)
  have sub : R.image f ⊆ K.sigma I := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr (mem_filter.mp hq).2
  have inj : Set.InjOn f ↑R := by
    intro p hp q hq h
    have a := hS p.1 (mem_sigma.mp (mem_filter.mp hp).1).1
    have b := hS q.1 (mem_sigma.mp (mem_filter.mp hq).1).1
    obtain ⟨e,d⟩ := Sigma.mk.inj h
    have c : p.2 = q.2 := eq_of_heq d
    exact Sigma.ext (by omega) d
  rw [sum_sigma',sum_sigma']
  unfold diagTerm
  rw [← sum_filter]
  change (∑ p ∈ R, g (f p).1 (f p).2) ≤ _
  rw [← sum_image (f:=fun p => g p.1 p.2) (g:=f) inj]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hg _ _)

lemma avg_add (S : Finset (Cube n)) (m₁ m₂ : Cube n → ℝ) :
    avg S (m₁+m₂) = avg S m₁ + avg S m₂ := by
  simp only [avg,Pi.add_apply,sum_add_distrib,add_div]

lemma correction_add (u : ℕ) (B : ℝ) (m₁ m₂ : Cube n → ℝ) (z y : Cube n) :
    correction u B (m₁+m₂) z y = correction u B m₁ z y + correction u B m₂ z y := by
  unfold correction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [avg_add,avg_add]
  ring

lemma avg_zero {S : Finset (Cube n)} (hs : S ⊆ lev n r) (hm : ∀ x, x.card = r → m x = 0) :
    avg S m = 0 := by
  rw [avg,sum_eq_zero (fun x hx => hm x (in_lev.mp (hs hx))),zero_div]

lemma avg_unit (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (S : Finset (Cube n)) :
    0 ≤ avg S m ∧ avg S m ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg (fun x _ => (hm x).1)) (by positivity),?_⟩
  by_cases hs : S.card = 0
  · simp [avg,hs]
  apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))).mpr
  simpa using sum_le_card_nsmul S m 1 (fun x _ => (hm x).2)

end Furedi.ExactFlow
