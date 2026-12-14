import USlots

/-! The last joint matching. Unused sources in P go to dummy targets.
Dummy labels are drawn from the last full slot so that they cannot be
mistaken for real targets. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Cells
variable [Target]

variable {n k : ℕ} {a : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
variable (B : Cells n k a)

def Edge (U : Finset (Cube n)) (x y : Cube n) :=
  (x ∈ B.slot (k-2) ∧ y ∈ B.slot (k-1) ∪ B.slot k ∧ x ⊂ y) ∨
  (x ∈ B.slot (k-1) ∧ y ∈ B.slot k ∧ x ⊂ y) ∨
  (x ∈ B.slot (k-1) ∧ y ∈ U)

lemma residual (D : Diagram n k a g) :
    (∑ i ∈ range (n+1), (a i k - g i)) + M n =
      (B.slot (k-1)).card + (B.slot k).card := by
  have h : (∑ i ∈ range (n+1), (a i k - g i)) + (∑ i ∈ range (n+1), g i) =
      ∑ i ∈ range (n+1), a i k := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (D.part i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have h1 := D.total
  rw [sum_add_distrib] at h1
  rw [B.card_slot (by omega : k-1 ≤ k),B.card_slot (le_refl k)]
  omega

lemma Q_bound (D : Diagram n k a g) : (B.slot k).card ≤ M n := by
  have h : (∑ i ∈ range (n+1), (a i k - g i)) ≤ (B.slot (k-1)).card := by
    rw [B.card_slot (by omega : k-1 ≤ k)]
    exact (D.last n le_rfl).trans (by rw [sum_range_succ]; omega)
  have := B.residual D
  omega

lemma lift_first (hk : 2 ≤ k) (D : Diagram n k a g) (T V : Finset (Cube n))
    (h1 : B.Reaches (k-2) (k-1) T V) (h2 : B.Reaches (k-2) k T V) :
    ((B.slot (k-2) ∩ T).card:ℝ) ≤ ((B.slot (k-1) ∩ V).card:ℝ) +
      ∑ i ∈ range (n+1), (g i:ℝ)*B.frac k V i := by
  have hd : k-2 ≤ k := by omega
  have he : k-1 ≤ k := by omega
  have h := U.weighted (fun i => a i (k-2)) (fun i => a i (k-1) + g i)
    (B.frac (k-2) T) (fun i =>
      (a i (k-1):ℝ)*B.frac (k-1) V i + (g i:ℝ)*B.frac k V i) n 1 D.next
    (fun i _ => add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (B.frac_nonneg _ _ _))
      (mul_nonneg (Nat.cast_nonneg _) (B.frac_nonneg _ _ _)))
    (fun i j hij hj => by
      rw [Nat.cast_add,add_mul]
      exact add_le_add (B.transport hd he h1 hij hj _ le_rfl)
        (B.transport hd le_rfl h2 hij hj _ (D.part j hj)))
    (by norm_num) (fun i hi => B.frac_le hd T hi)
  rw [B.sum_frac hd,sum_add_distrib,B.sum_frac he,D.full (k-2) (by omega),
    D.total,sub_self,zero_mul,add_zero] at h
  exact h

lemma lift_last (D : Diagram n k a g) (T V U' : Finset (Cube n))
    (hdum : U'.card = M n - (B.slot k).card)
    (h1 : B.Reaches (k-1) k T V)
    (h2 : (B.slot (k-1) ∩ T).Nonempty → U' ⊆ V) :
    ((B.slot (k-1) ∩ T).card:ℝ) ≤
      (∑ i ∈ range (n+1), (↑(a i k - g i):ℝ)*B.frac k V i) + (U' ∩ V).card := by
  have hd : k-1 ≤ k := by omega
  let b : ℝ := if (B.slot (k-1) ∩ T).Nonempty then 1 else 0
  have h0 : 0 ≤ b := by unfold b; split <;> norm_num
  have hb (i : ℕ) (hi : i ≤ n) : B.frac (k-1) T i ≤ b := by
    unfold b
    split
    · exact B.frac_le hd _ hi
    next hz => exact (B.frac_zero T hz hi).le
  have h := U.weighted (fun i => a i (k-1)) (fun i => a i k - g i)
    (B.frac (k-1) T) (fun i => (↑(a i k - g i):ℝ)*B.frac k V i) n b D.last
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (B.frac_nonneg _ _ _))
    (fun i j hij hj => B.transport hd le_rfl h1 hij hj _ (Nat.sub_le _ _))
    h0 hb
  rw [B.sum_frac hd,← B.card_slot hd] at h
  apply h.trans
  apply add_le_add_left
  unfold b
  split
  next ht =>
    rw [mul_one,inter_eq_left.mpr (h2 ht)]
    have hs : (B.slot (k-1)).card = (∑ i ∈ range (n+1), (a i k - g i)) + U'.card := by
      have := B.residual D
      have := B.Q_bound D
      omega
    rw [hs,Nat.cast_add]
    linarith
  · rw [mul_zero]; positivity

lemma lift_sum (D : Diagram n k a g) (V : Finset (Cube n)) :
    (∑ i ∈ range (n+1), (g i:ℝ)*B.frac k V i) +
    (∑ i ∈ range (n+1), (↑(a i k - g i):ℝ)*B.frac k V i) =
      (B.slot k ∩ V).card := by
  rw [← sum_add_distrib,← B.sum_frac (le_refl k)]
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.cast_sub (D.part i (Nat.le_of_lt_succ (mem_range.mp hi)))]
  ring

omit [Target] in
lemma dummy_disjoint (hk : 2 ≤ k) (U' : Finset (Cube n)) (hu : U' ⊆ B.slot (k-2)) :
    Disjoint (B.slot (k-1) ∪ B.slot k) U' := by
  have h1 := B.disjoint (by omega : k-1 ≤ k) (by omega : k-2 ≤ k) (by omega)
  have h2 := B.disjoint (le_refl k) (by omega : k-2 ≤ k) (by omega)
  exact Disjoint.mono_right hu (disjoint_union_left.mpr ⟨h1,h2⟩)

lemma joint (hk : 2 ≤ k) (D : Diagram n k a g) (U' : Finset (Cube n))
    (hu : U' ⊆ B.slot (k-2)) (hdum : U'.card = M n - (B.slot k).card) :
    Nonempty (U.Perfect (B.slot (k-2) ∪ B.slot (k-1))
      (B.slot (k-1) ∪ B.slot k ∪ U') (B.Edge U')) := by
  have hXP := B.disjoint (by omega : k-2 ≤ k) (by omega : k-1 ≤ k) (by omega)
  have hPQ := B.disjoint (by omega : k-1 ≤ k) (le_refl k) (by omega)
  have hU := B.dummy_disjoint hk U' hu
  apply U.Perfect.obtain_of_hall
  · rw [card_union_of_disjoint hXP,card_union_of_disjoint hU,card_union_of_disjoint hPQ,
      B.full D (by omega : k-2 < k-1),hdum]
    have := B.Q_bound D
    omega
  intro T hT V hV
  have h1 := B.lift_first hk D T V
    (fun x hx ht y hy hxy => hV x ht y (mem_union_left _ (mem_union_left _ hy))
      (Or.inl ⟨hx,mem_union_left _ hy,hxy⟩))
    (fun x hx ht y hy hxy => hV x ht y (mem_union_left _ (mem_union_right _ hy))
      (Or.inl ⟨hx,mem_union_right _ hy,hxy⟩))
  have h2 := B.lift_last D T V U' hdum
    (fun x hx ht y hy hxy => hV x ht y (mem_union_left _ (mem_union_right _ hy))
      (Or.inr (Or.inl ⟨hx,hy,hxy⟩)))
    (by
      rintro ⟨x,hx⟩ y hy
      obtain ⟨hxp,hxt⟩ := mem_inter.mp hx
      exact hV x hxt y (mem_union_right _ hy) (Or.inr (Or.inr ⟨hxp,hy⟩)))
  apply le_trans _ (card_le_card (show (B.slot (k-1) ∪ B.slot k ∪ U') ∩ V ⊆ V
    from inter_subset_right))
  have hT' : T.card = (B.slot (k-2) ∩ T).card + (B.slot (k-1) ∩ T).card := by
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hXP),
      ← union_inter_distrib_right,inter_eq_right.mpr hT]
  rw [hT',union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left hU),union_inter_distrib_right,
    card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hPQ)]
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  linarith only [h1,h2,B.lift_sum D V]

end Furedi.Cells
