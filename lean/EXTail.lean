import EXCard

/-!
The hypergeometric tail counts a family of sets. The last estimates sum the
tails near the far end of the range, uniformly in the size of the jump.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 700000

lemma outside_bound (x y : Cube n) :
    (x \ y).card ≤ min x.card (n-y.card) := by
  have e : yᶜ.card = n - y.card := by rw [card_compl,Fintype.card_fin]
  rw [← e]
  exact le_min (card_le_card sdiff_subset)
    (card_le_card fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2)

lemma shell_partition {M : Type*} [AddCommMonoid M] (hy : y.card = u+1) (r : ℕ)
    (f : Cube n → M) :
    (∑ d ∈ range (min r (n-(u+1))+1), ∑ x ∈ shell r d y, f x) =
      ∑ x ∈ lev n r, f x := by
  apply sum_fiberwise_of_maps_to (g:=fun x => (x \ y).card)
  intro x hx
  have e := outside_bound x y
  rw [in_lev.mp hx,hy] at e
  exact mem_range.mpr (Nat.lt_succ_of_le e)

lemma tail_eq_card (hy : y.card = u+1) (r i : ℕ) :
    tail n u r i = ((lev n r).filter fun x => i < (x \ y).card).card := by
  have e : ((lev n r).filter fun x =>
      (x \ y).card ∈ Ico (i+1) (min r (n-(u+1))+1)) =
      ((lev n r).filter fun x => i < (x \ y).card) := by
    ext x
    simp only [mem_filter,in_lev,mem_Ico]
    have b := outside_bound x y
    rw [hy] at b
    omega
  rw [← e,← sum_card_fiberwise_eq_card_filter (g:=fun x => (x \ y).card)]
  apply sum_congr rfl
  intro d hd
  change _ = (shell r d y).card
  rw [shell_card y (by have := mem_Ico.mp hd; omega),hy]

lemma lev_nonempty (hu : u ≤ n) : (lev n u).Nonempty := by
  rw [← card_pos,lev_card]
  exact Nat.choose_pos hu

lemma tail_le_choose (hu : u < n) (r i : ℕ) : tail n u r i ≤ n.choose r := by
  obtain ⟨y,hy⟩ := lev_nonempty (Nat.succ_le_of_lt hu)
  rw [tail_eq_card (in_lev.mp hy),← lev_card]
  exact card_filter_le _ _

lemma small_inter_card (y : Cube n) (t : ℕ) :
    (univ.filter fun x : Cube n => (x ∩ y).card ≤ t).card ≤
      2^(n-y.card) * ∑ b ∈ range (t+1), y.card.choose b := by
  have e : 2^(n-y.card) = yᶜ.powerset.card := by
    rw [card_powerset,card_compl,Fintype.card_fin]
  have c : (∑ b ∈ range (t+1), y.card.choose b) =
      (y.powerset.filter fun x => x.card ∈ range (t+1)).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    apply sum_congr rfl
    intro b _
    rw [← card_powersetCard]
    congr 1
    ext a
    simp [mem_powersetCard]
  rw [e,c,← card_product]
  apply card_le_card_of_injOn (fun x => (x \ y,x ∩ y))
  · intro x hx
    refine mem_product.mpr ⟨mem_powerset.mpr ?_,mem_filter.mpr ⟨mem_powerset.mpr
      inter_subset_right,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)⟩⟩
    exact fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2
  · intro a _ b _ h
    obtain ⟨p,q⟩ := Prod.mk.inj h
    ext i
    have g := congrArg (fun w => i ∈ w) p
    have k := congrArg (fun w => i ∈ w) q
    simp only [mem_sdiff,mem_inter,eq_iff_iff] at g k
    tauto

private def cutoff (y : Cube n) (t r : ℕ) :=
  (univ.filter fun x : Cube n => (x ∩ y).card ≤ t).filter fun x => x.card = r

private lemma tail_cutoff (hy : y.card = u+1) {t : ℕ} (h : r ≤ t+i+1) :
    tail n u r i ≤ (cutoff y t r).card := by
  rw [tail_eq_card hy]
  apply card_le_card
  intro x hx
  obtain ⟨hxr,hxi⟩ := mem_filter.mp hx
  rw [in_lev] at hxr
  have := card_inter_add_card_sdiff x y
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hxr⟩

private lemma sum_cutoff (y : Cube n) (t u : ℕ) :
    ∑ r ∈ range (u+1), (cutoff y t r).card ≤
      2^(n-y.card) * ∑ b ∈ range (t+1), y.card.choose b := by
  unfold cutoff
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans (small_inter_card y t)

/-- The tail bound on one diagonal k = u+1-r+i. -/
lemma tail_diagonal (hu : u < n) {t k : ℕ} (hk : u ≤ k+t) :
    ∑ r ∈ range (u+1), tail n u r (k-(u+1-r)) ≤
      2^(n-(u+1)) * ∑ b ∈ range (t+1), (u+1).choose b := by
  obtain ⟨y,hy⟩ := lev_nonempty (Nat.succ_le_of_lt hu)
  rw [in_lev] at hy
  have b := sum_cutoff y t u
  rw [hy] at b
  refine le_trans (sum_le_sum ?_) b
  intro r hr
  rw [mem_range] at hr
  exact tail_cutoff hy (by omega)

/-- Up to t+1 diagonals at the far end. No comparison to the middle
rank is needed, so the result is also valid above the middle. -/
lemma tail_far (hu : u < n) (t : ℕ) :
    (∑ r ∈ range (u+1), ∑ i ∈ (range (min r (n-(u+1)))).filter
      (fun i => u ≤ u+1-r+i+t), tail n u r i) ≤
      (t+1) * (2^(n-(u+1)) * ∑ b ∈ range (t+1), (u+1).choose b) := by
  obtain ⟨y,hy⟩ := lev_nonempty (Nat.succ_le_of_lt hu)
  rw [in_lev] at hy
  have b := sum_cutoff y t u
  rw [hy] at b
  apply le_trans _ (Nat.mul_le_mul_left (t+1) b)
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [mem_range] at hr
  let S := (range (min r (n-(u+1)))).filter fun i => u ≤ u+1-r+i+t
  have c : S.card ≤ t+1 := by
    have a : S ⊆ Ico (r-(t+1)) r := by
      intro i hi
      simp only [S,mem_filter,mem_range] at hi
      rw [mem_Ico]
      omega
    apply (card_le_card a).trans
    rw [Nat.card_Ico]
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ c)
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  exact tail_cutoff hy (by have := (mem_filter.mp hi).2; omega)

end Furedi.ExactFlow
