import EXShadowConstants
import EXShadowTail
import EXDiagonal
import EXShadow

/-!
# Deterministic shadow theorem after the local tests

For each indicator family there are at most seven far diagonals,
a regular range, and possibly one row of adjacent-rank terms.
The two families may overlap, so repeated representatives are retained.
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

private def farPart (n u r i : ℕ) : ℝ :=
  if u ≤ u+1-r+i+6 then (tail n u r i:ℝ) / n.choose u else 0

private def regPart (n u b : ℕ) :=
  diagTerm u (Ico b (u-6)) (fun _ => range (n-(u+1)-6))
    (fun k i => radiusFactor n u k * pairFactor (n-(u+1)) i)

private def adjPart (n u : ℕ) :=
  diagTerm u (Ico 2 (u-6)) (fun k => {k-1})
    (fun k i => radiusFactor n u k * pairFactor (n-(u+1)) i)

private def specialPart (u : ℕ) :=
  diagTerm u {1} (fun _ => {0}) (fun _ _ => 95/100)

private def extraPart (n u : ℕ) (allow : Prop) (r i : ℕ) : ℝ :=
  if allow then adjPart n u r i + specialPart u r i else 0

namespace ShadowZone

private lemma reg_sum (h : ShadowZone n u) (b : ℕ) :
    (∑ r ∈ range (u+1), ∑ i ∈ range (min r (n-(u+1))), regPart n u b r i) ≤
      (134/100) * ∑ k ∈ Ico b (u-6), radiusFactor n u k := by
  unfold regPart
  apply le_trans (sum_diag (fun _ hr => Nat.le_of_lt_succ (mem_range.mp hr))
    (fun _ _ => mul_nonneg (radiusFactor_nonneg _ _ _) (pairFactor_nonneg _ _)) _)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_sum,mul_comm (134/100)]
  exact mul_le_mul_of_nonneg_left (pair_sum h.v_min) (radiusFactor_nonneg _ _ _)

private lemma extra_sum (h : ShadowZone n u) (allow : Prop) :
    (∑ r ∈ range (u+1), ∑ i ∈ range (min r (n-(u+1))), extraPart n u allow r i) ≤
      if allow then 31/1000 + 95/100 else 0 := by
  by_cases ha : allow
  · simp only [extraPart,ha,if_true,sum_add_distrib]
    apply add_le_add
    · unfold adjPart
      apply le_trans (sum_diag (fun _ hr => Nat.le_of_lt_succ (mem_range.mp hr))
        (fun _ _ => mul_nonneg (radiusFactor_nonneg _ _ _) (pairFactor_nonneg _ _)) _)
      simpa only [sum_singleton] using h.adjacent
    · unfold specialPart
      apply le_trans (sum_diag (fun _ hr => Nat.le_of_lt_succ (mem_range.mp hr))
        (fun _ _ => by norm_num) _)
      simp
  simp [extraPart,ha]

private lemma tail_ratio (h : ShadowZone n u) (hr : r ≤ u) (i : ℕ) :
    (tail n u r i:ℝ) / n.choose u ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos h.lt.le))).mpr
  exact_mod_cast (tail_le_choose h.lt r i).trans (Route.choose_left hr (Nat.le_of_succ_le h.mid))

private lemma regular (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (ht : ShadowTests u m p z y) (hr : r ≤ u) (hi : i < min r (n-(u+1)))
    (hne : ¬(r=u ∧ i=0)) :
    (tail n u r i:ℝ) / n.choose u * (avg (testA r i z y) m - avg (testB r i z y) m) ≤
      radiusFactor n u (u+1-r+i) * pairFactor (n-(u+1)) i := by
  have t := ht r hr i hi
  rw [if_neg hne,testA_card he hi hr,testB_card he hi hr] at t
  apply le_trans _ (mul_le_of_le_one_left
    (mul_nonneg (radiusFactor_nonneg _ _ _) (pairFactor_nonneg _ _)) (h.tail_ratio hr i))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← shadowRad_pair]
  linarith only [t.1,t.2]

private lemma one_term (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (ht : ShadowTests u m p z y)
    (hb : 2 ≤ b) (allow : Prop)
    (hs : ∀ x, x.card ≤ u → u+1 < x.card+b → (x.card=u ∧ allow) ∨ m x = 0)
    (hr : r ≤ u) (hi : i < min r (n-(u+1))) :
    (tail n u r i:ℝ) / n.choose u * (avg (testA r i z y) m - avg (testB r i z y) m) ≤
      farPart n u r i + regPart n u b r i + extraPart n u allow r i := by
  have hf : 0 ≤ farPart n u r i := by unfold farPart;split <;> positivity
  have hg : 0 ≤ regPart n u b r i := diagTerm_nonneg (fun _ _ =>
    mul_nonneg (radiusFactor_nonneg _ _ _) (pairFactor_nonneg _ _)) _ _ _
  have ha : 0 ≤ adjPart n u r i := diagTerm_nonneg (fun _ _ =>
    mul_nonneg (radiusFactor_nonneg _ _ _) (pairFactor_nonneg _ _)) _ _ _
  have hd : 0 ≤ specialPart u r i := diagTerm_nonneg (fun _ _ => by norm_num) _ _ _
  have hx : 0 ≤ extraPart n u allow r i := by unfold extraPart;split <;> positivity
  by_cases far : u ≤ u+1-r+i+6
  · apply le_trans _ (le_add_of_nonneg_right hx)
    apply le_trans _ (le_add_of_nonneg_right hg)
    rw [farPart,if_pos far]
    apply mul_le_of_le_one_right (by positivity)
    exact (sub_le_self _ (avg_unit hm _).1).trans (avg_unit hm _).2
  by_cases regular : r+b ≤ u+1
  · apply le_trans _ (le_add_of_nonneg_right hx)
    apply le_trans _ (le_add_of_nonneg_left hf)
    have := h.le_v
    have e : u+1-r+i ∈ Ico b (u-6) ∧ i ∈ range (n-(u+1)-6) := by
      rw [mem_Ico,mem_range]
      omega
    rw [regPart,diagTerm,if_pos e]
    exact h.regular he ht hr hi (by omega)
  by_cases exc : r=u ∧ allow
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg hf hg))
    rw [extraPart,if_pos exc.2]
    by_cases h0 : i=0
    · apply le_trans _ (le_add_of_nonneg_left ha)
      have g : r=u ∧ i=0 := ⟨exc.1,h0⟩
      have t := ht r hr i hi
      rw [if_pos g] at t
      have e : u+1-r+i ∈ ({1} : Finset ℕ) ∧ i ∈ ({0} : Finset ℕ) := by
        simp only [mem_singleton];omega
      rw [specialPart,diagTerm,if_pos e]
      exact (mul_le_mul_of_nonneg_left t (by positivity)).trans
        (mul_le_of_le_one_left (by norm_num) (h.tail_ratio hr i))
    apply le_trans _ (le_add_of_nonneg_right hd)
    have e : u+1-r+i ∈ Ico 2 (u-6) ∧ i ∈ ({u+1-r+i-1} : Finset ℕ) := by
      rw [mem_Ico,mem_singleton]
      omega
    rw [adjPart,diagTerm,if_pos e]
    exact h.regular he ht hr hi (by omega)
  have zero (x : Cube n) (hxr : x.card = r) : m x = 0 :=
    (hs x (by omega) (by omega)).resolve_left (by rwa [hxr])
  rw [avg_zero (testA_subset _ _ _ _) zero,avg_zero (testB_subset _ _ _ _) zero,
    sub_self,mul_zero]
  positivity

private lemma one_family (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (ht : ShadowTests u m p z y)
    (hb : 2 ≤ b) (allow : Prop)
    (hs : ∀ x, x.card ≤ u → u+1 < x.card+b → (x.card=u ∧ allow) ∨ m x = 0) :
    correction u (n.choose u) m z y ≤ 2/1000000 +
      (134/100)*(∑ k ∈ Ico b (u-6), radiusFactor n u k) +
      if allow then 31/1000 + 95/100 else 0 := by
  unfold correction
  apply le_trans (sum_le_sum (fun r hr => sum_le_sum (fun i hi =>
    h.one_term he hm ht hb allow hs (Nat.le_of_lt_succ (mem_range.mp hr)) (mem_range.mp hi))))
  simp only [sum_add_distrib]
  apply add_le_add _ (h.extra_sum allow)
  apply add_le_add _ (h.reg_sum b)
  simpa only [farPart,sum_filter] using h.tail_bound

theorem skip_two (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (ht : ShadowTests u m p z y)
    (hs : Skips u 2 m) :
    correction u (n.choose u) m z y ≤ 2/1000000 + 35/100 := by
  have a := h.one_family he hm ht (by norm_num : 2 ≤ 2) False
    (fun x h₁ h₂ => .inr (hs x h₁ h₂))
  simp only [if_false,add_zero] at a
  exact a.trans (add_le_add_left h.middle_two _)

theorem skip_six (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (ht : ShadowTests u m p z y)
    (hs : Skips u 6 m) :
    correction u (n.choose u) m z y ≤ 2/1000000 + 6/1000 := by
  have a := h.one_family he hm ht (by norm_num : 2 ≤ 6) False
    (fun x h₁ h₂ => .inr (hs x h₁ h₂))
  simp only [if_false,add_zero] at a
  exact a.trans (add_le_add_left h.middle_six _)

theorem with_adjacent (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (ht : ShadowTests u m p z y)
    (hs : ∀ x, x.card < u → u+1 < x.card+6 → m x = 0) :
    correction u (n.choose u) m z y ≤ 2/1000000 + 6/1000 + (31/1000 + 95/100) := by
  have a := h.one_family he hm ht (by norm_num : 2 ≤ 6) True (by
    intro x hx he
    by_cases h : x.card = u
    · exact .inl ⟨h,trivial⟩
    exact .inr (hs x (by omega) he))
  rw [if_pos trivial] at a
  exact a.trans (add_le_add_right (add_le_add_left h.middle_six _) _)

end ShadowZone

theorem shadow_bound (h : ShadowZone n u) (he : (z,y) ∈ edges n u)
    (h₁ : ∀ x, 0 ≤ m₁ x ∧ m₁ x ≤ 1) (h₂ : ∀ x, 0 ≤ m₂ x ∧ m₂ x ≤ 1)
    (hp : ShadowPattern u m₁ m₂) (t₁ : ShadowTests u m₁ p₁ z y)
    (t₂ : ShadowTests u m₂ p₂ z y) :
    correction u (n.choose u) (m₁+m₂) z y ≤ 1 := by
  rw [correction_add]
  rcases hp with ⟨a,b⟩|⟨a,b⟩
  · linarith only [h.skip_two he h₁ t₁ a,h.skip_two he h₂ t₂ b]
  linarith only [h.with_adjacent he h₁ t₁ a,h.skip_six he h₂ t₂ b]

theorem shadow_perfect_of_tests {α : Type*} [Fintype α] {X : α → Cube n}
    (h : ShadowZone n u) (hX : ∀ a, (X a).card ≤ u)
    (hc : n.choose u + Fintype.card α = n.choose (u+1))
    (hex : counts X = m₁+m₂)
    (h₁ : ∀ x, 0 ≤ m₁ x ∧ m₁ x ≤ 1) (h₂ : ∀ x, 0 ≤ m₂ x ∧ m₂ x ≤ 1)
    (hp : ShadowPattern u m₁ m₂)
    (t₁ : ∀ e ∈ edges n u, ShadowTests u m₁ p₁ e.1 e.2)
    (t₂ : ∀ e ∈ edges n u, ShadowTests u m₂ p₂ e.1 e.2) :
    ∃ f : (↥(lev n u) ⊕ α) ≃ ↥(lev n (u+1)), ∀ a, sources u X a ⊆ (f a).val := by
  apply shadow_perfect h.lt hX hc
  rw [hex]
  rintro ⟨z,y⟩ he
  exact shadow_bound h he h₁ h₂ hp (t₁ _ he) (t₂ _ he)

end Furedi.ExactFlow
