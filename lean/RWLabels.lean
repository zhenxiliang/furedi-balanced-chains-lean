import RWActual

/-!
# Tie labels to the sorted slots by their lengths

The row and column identities imply the exact multiplicities of the
original lengths and target lengths after reinserting all reserves.
A fiberwise equivalence installs the labels once and for all, also in
the presence of repeated lengths and empty supplemental labels.
-/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

lemma equate_lengths {I K : Type} [Fintype I] [Fintype K] (f : I → ℕ) (g : K → ℕ)
    (H : ∀ d, (∑ i, if f i = d then 1 else 0 : ℕ) =
      (∑ j, if g j = d then 1 else 0 : ℕ)) :
    ∃ e : I ≃ K, ∀ i, g (e i) = f i := by
  have he (d : ℕ) : Fintype.card {i // f i = d} = Fintype.card {j // g j = d} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter]
    exact H d
  let σ := fun d => Fintype.equivOfCardEq (he d)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaFiberEquiv g)),?_⟩
  intro i
  exact (σ (f i) ⟨i,rfl⟩).property

lemma Book.targets_zero (A : Book n m q h long M U) (l : ℕ) (hl : h+2 ≤ l) :
    A.targets l = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  have hlong : (if long then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have a := A.zero i
  have b := (Tile.fits_iff.mp (A.mainFit i)).2
  cases e : A.main i <;> simp only [e,Tile.left,Tile.right,Tile.len] at a b ⊢ <;> omega

lemma Reserve.extra_count (Y : Reserve h) (A : Book n m q h long M U)
    (ht : ∀ i, Y.d₁ < i → A.additions i = 0) (l : ℕ) :
    (∑ t, if Y.extraLen A t = l then 1 else 0 : ℕ) = A.additions l := by
  rw [Y.sum_supplement A (fun d _ => if d = l then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]
  have hp : Y.pick A l ≤ A.additions l := by
    unfold Reserve.pick
    split
    · exact Y.reserved_le _ _ _
    exact Nat.zero_le _
  change (if l < Y.d₁ + 1 then Y.left A l else 0) + Y.pick A l = _
  unfold Reserve.left
  by_cases hh : l < Y.d₁+1
  · rw [if_pos hh,Nat.sub_add_cancel hp]
  have := ht l (by omega)
  rw [if_neg hh]
  omega

namespace Flow
variable (F : Flow Y A)

lemma orig_count (i : ℕ) :
    (∑ r, if F.orig r = i then 1 else 0 : ℕ) = rods n q i := by
  rw [F.sum_rods (fun x _ _ _ _ => if x = i then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq']
  have hr := F.row i
  simp only [Reserve.reservedRows,sum_add_distrib,sum_ite_irrel,sum_const_zero] at hr
  by_cases he : i ∈ range (q+2)
  · rw [if_pos he,hr]
  have hz : rods n q i = 0 := by
    rw [mem_range] at he
    exact if_neg (by omega)
  rw [if_neg he]
  omega

lemma goal_count (l : ℕ) :
    (∑ r, if F.goal r = l then 1 else 0 : ℕ) = A.targets l := by
  rw [F.sum_rods (fun _ x _ _ _ => if x = l then 1 else 0)]
  rw [sum_comm (s := range (q+2))]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq']
  have hc := F.col l
  simp only [Reserve.reservedCols,sum_add_distrib,sum_ite_irrel,sum_const_zero] at hc
  by_cases he : l ∈ range (h+2)
  · rw [if_pos he,hc]
  rw [if_neg he]
  rw [mem_range] at he
  have hz := A.targets_zero l (by omega)
  omega

lemma orig_bounds (r : F.Rod) : 0 < F.orig r ∧ F.orig r ≤ q+1 := by
  have h : 0 < rods n q (F.orig r) := by
    rw [← F.orig_count,← card_filter]
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  unfold rods at h
  split at h
  · assumption
  omega

lemma present : Nonempty F.Rod := by
  by_contra h
  haveI : IsEmpty F.Rod := not_nonempty_iff.mp h
  have he := F.orig_count (q+1)
  simp [rods] at he

lemma match_main :
    ∃ e : F.Rod ≃ Items A.mainQty, ∀ r, (A.main (e r).1).len long = F.goal r := by
  apply equate_lengths F.goal (fun i : Items A.mainQty => (A.main i.1).len long)
  intro d
  rw [F.goal_count,sum_items A.mainQty (fun i => if (A.main i).len long = d then 1 else 0)]
  simp only [Book.targets,mul_ite,mul_one,mul_zero]

lemma match_extra (H : F.Check) :
    ∃ e : Y.Supplement A ≃ Items A.extraQty,
      ∀ t, (A.extra (e t).1).len long = Y.extraLen A t := by
  apply equate_lengths (Y.extraLen A) (fun i : Items A.extraQty => (A.extra i.1).len long)
  intro d
  rw [Y.extra_count A H.extras,sum_items A.extraQty (fun i => if (A.extra i).len long = d then 1 else 0)]
  simp only [Book.additions,mul_ite,mul_one,mul_zero]

end Flow
end
end Furedi.Outer.Design
