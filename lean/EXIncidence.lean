import EXTail

/-!
# Incidence averages on an edge star

Pull an average over a sample through a sum over the neighbors. Every
point of the resulting shell occurs the same number of times.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

lemma sum_upper_insert {M : Type*} [AddCommMonoid M] (hz : z.card = u) (f : Cube n → M) :
    ∑ y ∈ upper u z, f y = ∑ a ∈ zᶜ, f (insert a z) := by
  symm
  apply sum_bij (fun a _ => insert a z)
  · intro a ha
    exact in_upper.mpr ⟨by rw [card_insert_of_not_mem (mem_compl.mp ha),hz],subset_insert _ _⟩
  · intro a ha b _ he
    have hm : a ∈ insert b z := he ▸ mem_insert_self a z
    exact (mem_insert.mp hm).resolve_right (mem_compl.mp ha)
  · intro y hy
    obtain ⟨cy,hzy⟩ := in_upper.mp hy
    obtain ⟨a,ha,he⟩ := exists_eq_insert_iff.mpr ⟨hzy,by omega⟩
    exact ⟨a,mem_compl.mpr ha,he⟩
  · exact fun _ _ => rfl

lemma sum_lower_erase {M : Type*} [AddCommMonoid M] (hy : y.card = u+1) (f : Cube n → M) :
    ∑ z ∈ lower u y, f z = ∑ a ∈ y, f (y.erase a) := by
  symm
  apply sum_bij (fun a _ => y.erase a)
  · intro a ha
    exact in_lower.mpr ⟨by rw [card_erase_of_mem ha,hy];omega,erase_subset _ _⟩
  · intro a ha b _ he
    by_contra hne
    have hm : a ∈ y.erase b := mem_erase.mpr ⟨hne,ha⟩
    rw [← he] at hm
    exact not_mem_erase _ _ hm
  · intro z hz
    obtain ⟨cz,hzy⟩ := in_lower.mp hz
    obtain ⟨a,ha,he⟩ := exists_eq_insert_iff.mpr ⟨hzy,by omega⟩
    exact ⟨a,by rw [← he];exact mem_insert_self _ _,by rw [← he,erase_insert ha]⟩
  · exact fun _ _ => rfl

/-- Average a family of finite tests with constant sample size and constant
incidence count on their common support. -/
lemma sum_avg {α : Type*} {S : Finset α} {F : α → Finset (Cube n)} {T : Finset (Cube n)}
    {a b : ℕ} (ha : 0 < a) (ht : 0 < T.card)
    (hc : ∀ j ∈ S, (F j).card = a)
    (hs : ∀ j ∈ S, F j ⊆ T)
    (hb : ∀ x ∈ T, (S.filter fun j => x ∈ F j).card = b)
    (m : Cube n → ℝ) :
    ∑ j ∈ S, avg (F j) m = S.card * avg T m := by
  have double_count (g : Cube n → ℝ) :
      (∑ j ∈ S, ∑ x ∈ F j, g x) = b * ∑ x ∈ T, g x := by
    have red (j) (hj : j ∈ S) :
        ∑ x ∈ F j, g x = ∑ x ∈ T, if x ∈ F j then g x else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs j hj)]
    rw [sum_congr rfl red,sum_comm,mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [← sum_filter,sum_const,nsmul_eq_mul,hb x hx]
  have hcount := double_count (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hcount
  rw [sum_congr rfl (fun j hj => congrArg Nat.cast (hc j hj) :
    ∀ j ∈ S, ((F j).card:ℝ) = a),sum_const,nsmul_eq_mul] at hcount
  have p : (0:ℝ) < a := by exact_mod_cast ha
  have q : (0:ℝ) < T.card := by exact_mod_cast ht
  unfold avg
  rw [sum_congr rfl (fun j hj => by rw [hc j hj] :
      ∀ j ∈ S, (∑ x ∈ F j, m x) / ((F j).card:ℝ) = (∑ x ∈ F j, m x) / a),
    ← sum_div,double_count]
  field_simp
  linear_combination -(∑ x ∈ T, m x) * hcount

private lemma card_on (S x : Cube n) {p : Fin n → Prop} [DecidablePred p]
    (h : ∀ a ∈ S, p a ↔ a ∈ x) :
    (S.filter p).card = (x ∩ S).card := by
  rw [filter_congr h,filter_mem_eq_inter,inter_comm]

private lemma card_off (S x : Cube n) {p : Fin n → Prop} [DecidablePred p]
    (h : ∀ a ∈ S, p a ↔ a ∉ x) :
    (S.filter p).card = S.card - (x ∩ S).card := by
  rw [filter_congr h]
  have a := filter_card_add_filter_neg_card_eq_card (s:=S) (fun i => i ∈ x)
  rw [filter_mem_eq_inter,inter_comm] at a
  omega

lemma shell_pos (hy : y.card = u) (hr : r ≤ u) (hi : i ≤ min r (n-u)) :
    0 < (shell r i y).card := by
  rw [shell_card y (by omega),hy]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma insert_outside {a : Fin n} (ha : a ∉ z) (x : Cube n) :
    (x \ z).card = (x \ insert a z).card + if a ∈ x then 1 else 0 := by
  have h := outside_split x (subset_insert a z)
  rw [insert_sdiff_of_not_mem _ ha,sdiff_self,show insert a (⊥ : Cube n) = {a} by rfl,
    inter_singleton] at h
  by_cases hx : a ∈ x <;> simp [hx] at h ⊢ <;> exact h

private lemma erase_outside {a : Fin n} (ha : a ∈ y) (x : Cube n) :
    (x \ y.erase a).card = (x \ y).card + if a ∈ x then 1 else 0 := by
  have h := outside_split x (erase_subset a y)
  rw [sdiff_erase_self ha,inter_singleton] at h
  by_cases hx : a ∈ x <;> simp [hx] at h ⊢ <;> exact h

lemma testA_insert {a : Fin n} (ha : a ∉ z) :
    x ∈ testA r i z (insert a z) ↔ x ∈ shell r (i+1) z ∧ a ∈ x := by
  rw [mem_testA,mem_shell,insert_outside ha]
  by_cases h : a ∈ x <;> simp [h]
  omega

lemma testB_insert {a : Fin n} (ha : a ∉ z) :
    x ∈ testB r i z (insert a z) ↔ x ∈ shell r (i+1) z ∧ a ∉ x := by
  rw [mem_testB,mem_shell,insert_outside ha]
  by_cases h : a ∈ x <;> simp [h]
  omega

lemma testA_erase {a : Fin n} (ha : a ∈ y) :
    x ∈ testA r i (y.erase a) y ↔ x ∈ shell r i y ∧ a ∈ x := by
  rw [mem_testA,mem_shell,erase_outside ha]
  by_cases h : a ∈ x <;> simp [h]
  omega

lemma testB_erase {a : Fin n} (ha : a ∈ y) :
    x ∈ testB r i (y.erase a) y ↔ x ∈ shell r (i+1) y ∧ a ∉ x := by
  rw [mem_testB,mem_shell,erase_outside ha]
  by_cases h : a ∈ x <;> simp [h]
  omega

lemma edge_insert (hz : z.card = u) {a : Fin n} (ha : a ∈ zᶜ) :
    (z,insert a z) ∈ edges n u :=
  in_edges.mpr ⟨hz,(card_insert_of_not_mem (mem_compl.mp ha)).trans
    (congrArg Nat.succ hz),subset_insert _ _⟩

lemma edge_erase (hy : y.card = u+1) {a : Fin n} (ha : a ∈ y) :
    (y.erase a,y) ∈ edges n u :=
  in_edges.mpr ⟨by dsimp only; rw [card_erase_of_mem ha,hy];omega,hy,erase_subset _ _⟩

lemma avg_test_out (hz : z.card = u) (hi : i < min r (n-(u+1))) (hr : r ≤ u)
    (m : Cube n → ℝ) :
    ∑ y ∈ upper u z, (avg (testA r i z y) m - avg (testB r i z y) m) = 0 := by
  rw [sum_upper_insert hz,sum_sub_distrib,sub_eq_zero]
  have ht : 0 < (shell r (i+1) z).card := shell_pos hz hr (by omega)
  trans zᶜ.card * avg (shell r (i+1) z) m
  · apply sum_avg (b:=i+1) _ ht (fun a ha => testA_card (edge_insert hz ha) hi hr)
    · intro a ha x hx
      exact ((testA_insert (mem_compl.mp ha)).mp hx).1
    · intro x hx
      rw [card_on zᶜ x (fun a ha => by rw [testA_insert (mem_compl.mp ha),and_iff_right hx]),
        ← sdiff_eq_inter_compl]
      exact (mem_shell.mp hx).2
    · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  · symm
    apply sum_avg (b:=zᶜ.card-(i+1)) _ ht (fun a ha => testB_card (edge_insert hz ha) hi hr)
    · intro a ha x hx
      exact ((testB_insert (mem_compl.mp ha)).mp hx).1
    · intro x hx
      rw [card_off zᶜ x (fun a ha => by rw [testB_insert (mem_compl.mp ha),and_iff_right hx]),
        ← sdiff_eq_inter_compl,(mem_shell.mp hx).2]
    · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

lemma avg_test_in (hy : y.card = u+1) (hi : i < min r (n-(u+1))) (hr : r ≤ u)
    (m : Cube n → ℝ) :
    ∑ z ∈ lower u y, (avg (testA r i z y) m - avg (testB r i z y) m) =
      y.card * (avg (shell r i y) m - avg (shell r (i+1) y) m) := by
  rw [sum_lower_erase hy,sum_sub_distrib,mul_sub]
  apply congrArg₂ (· - ·)
  · apply sum_avg (b:=r-i) _ (shell_pos hy (by omega) (by omega))
      (fun a ha => testA_card (edge_erase hy ha) hi hr)
    · intro a ha x hx
      exact ((testA_erase ha).mp hx).1
    · intro x hx
      rw [card_on y x (fun a ha => by rw [testA_erase ha,and_iff_right hx])]
      have := card_inter_add_card_sdiff x y
      rw [mem_shell] at hx
      omega
    · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  · apply sum_avg (b:=y.card-(r-(i+1))) _ (shell_pos hy (by omega) (by omega))
      (fun a ha => testB_card (edge_erase hy ha) hi hr)
    · intro a ha x hx
      exact ((testB_erase ha).mp hx).1
    · intro x hx
      rw [card_off y x (fun a ha => by rw [testB_erase ha,and_iff_right hx])]
      have := card_inter_add_card_sdiff x y
      rw [mem_shell] at hx
      omega
    · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

end Furedi.ExactFlow
