import FCells
import FAssign

/-! Shadow inequalities compose through a nonempty intermediate rank.
Thus the block construction only needs tests on adjacent central ranks. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi

variable {n k r i j : ℕ} {a : ℕ → ℕ → ℕ}
variable {A B C : Finset (Cube n)}

namespace Shadow

lemma trans (hAB : Shadow A B) (hBC : Shadow B C) (hb : B.Nonempty) : Shadow A C := by
  intro T hT
  let V := B.filter (fun y => ∃ x ∈ T, x ⊂ y)
  let Y := C.filter (fun z => ∃ y ∈ V, y ⊂ z)
  let Z := C.filter (fun z => ∃ x ∈ T, x ⊂ z)
  have hs : Y ⊆ Z := by
    intro z hz
    obtain ⟨h1,y,hy,hyz⟩ := mem_filter.mp hz
    obtain ⟨_,x,hx,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h1,x,hx,Finset.lt_iff_ssubset.mp
      (lt_trans (Finset.lt_iff_ssubset.mpr hxy) (Finset.lt_iff_ssubset.mpr hyz))⟩
  have h1 : T.card * B.card ≤ A.card * V.card := hAB T hT
  have h2 : V.card * C.card ≤ B.card * Y.card := hBC V (filter_subset _ _)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hb)
  calc
    _ = T.card * B.card * C.card := by ring
    _ ≤ A.card * V.card * C.card := Nat.mul_le_mul_right _ h1
    _ = A.card * (V.card * C.card) := by ring
    _ ≤ A.card * (B.card * Z.card) := Nat.mul_le_mul_left _
      (h2.trans (Nat.mul_le_mul_left _ (card_le_card hs)))
    _ = A.card * Z.card * B.card := by ring

lemma full (n r : ℕ) : Shadow (lev n r) (lev n (r+1)) := by
  intro T hT
  let S := (lev n (r+1)).filter (fun y => ∃ x ∈ T, x ⊂ y)
  have h1 (x : Cube n) (hx : x ∈ T) : (S.filter (fun y => x ⊆ y)) = upper r x := by
    have hr := in_lev.mp (hT hx)
    ext y
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact in_upper.mpr ⟨in_lev.mp (mem_filter.mp h1).1,h2⟩
    · intro h
      obtain ⟨h1,h2⟩ := in_upper.mp h
      have hne : x ≠ y := by intro e; rw [e] at hr; omega
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨in_lev.mpr h1,x,hx,Finset.ssubset_iff_subset_ne.mpr ⟨h2,hne⟩⟩,h2⟩
  have h2 (y : Cube n) (hy : y ∈ S) : (T.filter (fun x => x ⊆ y)).card ≤ r+1 := by
    rw [← lower_card (in_lev.mp (mem_filter.mp hy).1)]
    apply card_le_card
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact in_lower.mpr ⟨in_lev.mp (hT ha),hb⟩
  have he : T.card * (n-r) ≤ S.card * (r+1) := by
    calc
      _ = ∑ x ∈ T, ∑ y ∈ S, if x ⊆ y then 1 else 0 := by
        symm
        refine sum_const_nat ?_
        intro x hx
        rw [← card_filter,h1 x hx,upper_card (in_lev.mp (hT hx))]
      _ = ∑ y ∈ S, ∑ x ∈ T, if x ⊆ y then 1 else 0 := sum_comm
      _ ≤ ∑ _y ∈ S, (r+1) := sum_le_sum fun y hy => by rw [← card_filter]; exact h2 y hy
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [lev_card,lev_card]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  calc
    _ = n.choose r * (T.card * (n-r)) := by rw [Nat.mul_assoc,Nat.choose_succ_right_eq]; ring
    _ ≤ n.choose r * (S.card * (r+1)) := Nat.mul_le_mul_left _ he
    _ = n.choose r * S.card * (r+1) := by ring

end Shadow

namespace Assignment

variable (M : Assignment n k a)

lemma piece_subset (hr : r ≤ n) (hA : Piece n k M.cell r A) : A ⊆ lev n r := by
  rcases hA with h|⟨d,hd,h⟩
  · rw [h]
  subst A
  exact fun x hx => in_lev.mpr (M.rank d hd r hr x hx)

lemma piece_ratio (hn : U.Big n) (D : Layout n k a) (hr : r ≤ n)
    (hA : Piece n k M.cell r A) (hne : A.Nonempty) :
    eta n ≤ ratio A r ∧ ratio A r ≤ 1 := by
  have hp : (0:ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hle : A.card ≤ n.choose r := (card_le_card (M.piece_subset hr hA)).trans_eq (lev_card _ _)
  refine ⟨?_,div_le_one_of_le₀ (Nat.cast_le.mpr hle) hp.le⟩
  rcases hA with h|⟨d,hd,h⟩
  · rw [h,ratio,lev_card,div_self hp.ne']
    linarith [hn.e_le]
  · subst A
    have hsize := M.size d hd r hr
    rw [ratio,hsize,le_div_iff₀ hp]
    exact D.dense r hr d hd ((card_pos.mpr hne).trans_eq hsize)

lemma piece_full (D : Layout n k a) (hr : r ≤ n) (ho : 3*r < n ∨ 2*n < 3*r)
    (hA : Piece n k M.cell r A) (hne : A.Nonempty) : A = lev n r := by
  apply eq_of_subset_of_card_le (M.piece_subset hr hA)
  rcases hA with h|⟨d,hd,h⟩
  · exact (congrArg Finset.card h.symm).le
  · subst A
    have hsize := M.size d hd r hr
    rw [lev_card,hsize,D.outside r hr ho d hd ((card_pos.mpr hne).trans_eq hsize)]

lemma adjacent (D : Layout n k a)
    (local_shadow : ∀ r, Central n r → ∀ A B, Piece n k M.cell r A →
      Piece n k M.cell (r+1) B → A.Nonempty → B.Nonempty → Shadow A B)
    (hr : r < n) (hA : Piece n k M.cell r A) (hB : Piece n k M.cell (r+1) B) :
    Shadow A B := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · by_cases hc : Central n r
      · exact local_shadow r hc A B hA hB ha hb
      have ho : 3*(r+1) < n ∨ 2*n < 3*r := by
        by_contra! he
        exact hc ⟨he.1,he.2,by omega⟩
      rw [M.piece_full D hr.le (by omega) hA ha,M.piece_full D hr (by omega) hB hb]
      exact Shadow.full _ _
    · rw [not_nonempty_iff_eq_empty.mp hb]
      intro T _
      simp
  · rw [not_nonempty_iff_eq_empty.mp ha]
    intro T hT
    have he : T = ∅ := subset_empty.mp hT
    simp [he]

lemma cells_of_adjacent (D : Layout n k a)
    (local_shadow : ∀ r, Central n r → ∀ A B, Piece n k M.cell r A →
      Piece n k M.cell (r+1) B → A.Nonempty → B.Nonempty → Shadow A B) :
    Nonempty (Cells n k a) := by
  have jump (i j : ℕ) (hi : i < j) (hj : j ≤ n) (A B : Finset (Cube n))
      (hA : Piece n k M.cell i A) (hB : Piece n k M.cell j B) : Shadow A B := by
    induction j, hi using Nat.le_induction generalizing B with
    | base => exact M.adjacent D local_shadow hj hA hB
    | succ j hij ih =>
      have hm : Piece n k M.cell j (lev n j) := Or.inl rfl
      have hn : (lev n j).Nonempty := card_pos.mp (by rw [lev_card]; exact Nat.choose_pos (by omega))
      exact (ih (by omega) _ hm).trans (M.adjacent D local_shadow hj hm hB) hn
  exact ⟨M.cell,M.size,M.rank,M.sep,M.cover,fun d e hd he i j hi hj =>
    jump i j hi hj _ _ (Or.inr ⟨d,hd,rfl⟩) (Or.inr ⟨e,he,rfl⟩)⟩

end Assignment
end Furedi
