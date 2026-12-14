import RWQueue

/-!
# Aligning phases by their total integer volumes

The two queues can have unrelated numbers of rows and priorities.
Matching positive-phase volumes and the total volume align all phase
boundaries, including the boundary of the ordinary phase.
-/
namespace Furedi.Outer.Rewire.Queue
open Finset
open scoped Classical
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [LinearOrder K] [LinearOrder L]
    {len w size : I → ℕ} {len' : J → ℕ} {d c k D : ℕ} {i : I} {j : J}

section Compare
variable {Q : Queue len K} {T : Queue len' L}

omit [LinearOrder K] in
lemma offset_top (h : ∀ i, Q.phase i ≤ D) : Q.offset (D+1) = ∑ i, len i := by
  have he : univ.filter (fun i => Q.phase i < D+1) = (univ : Finset I) := by
    ext i
    simp [Nat.lt_succ_iff,h i]
  rw [offset,he]

omit [LinearOrder K] [LinearOrder L] in
lemma offsets (hQ : ∀ i, Q.phase i ≤ D) (hT : ∀ j, T.phase j ≤ D)
    (tot : ∑ i, len i = ∑ j, len' j) (pos : ∀ d, 0 < d → Q.mass d = T.mass d) :
    ∀ d, Q.offset d = T.offset d := by
  have diff (d : ℕ) :
      Q.offset (d+1) + T.offset 1 = T.offset (d+1) + Q.offset 1 := by
    induction d with
    | zero => exact Nat.add_comm _ _
    | succ d ih =>
      rw [offset_succ Q (d+1),offset_succ T (d+1),pos _ (by omega)]
      omega
  have he := diff D
  rw [offset_top hQ,offset_top hT,tot] at he
  rintro (_|d)
  · rw [offset_zero,offset_zero]
  have := diff d
  omega

lemma same_phase (he : ∀ d, Q.offset d = T.offset d)
    (ht : Touch Q.line T.line i j) : Q.phase i = T.phase j := by
  rcases lt_trichotomy (Q.phase i) (T.phase j) with h|h|h
  · have e := (Q.line_stop i).trans (Q.offset_mono h)
    rw [he] at e
    exact (not_le_of_gt ht.2.2.2 (e.trans (T.line_start j))).elim
  · exact h
  have e := (T.line_stop j).trans (T.offset_mono h)
  rw [← he] at e
  exact (not_le_of_gt ht.2.2.1 (e.trans (Q.line_start i))).elim

lemma ordinary (ht : Touch Q.line T.line i j) (hi : Q.phase i = 0) (hj : T.phase j = 0) :
    Q.prior (Q.priority i) < Q.upto (Q.priority i) ∧
    T.prior (T.priority j) < Q.upto (Q.priority i) ∧
    Q.prior (Q.priority i) < T.upto (T.priority j) :=
  ⟨(Q.prior_le hi).trans_lt (ht.1.trans_le (Q.le_upto hi)),
    (T.prior_le hj).trans_lt (ht.2.2.2.trans_le (Q.le_upto hi)),
    (Q.prior_le hi).trans_lt (ht.2.2.1.trans_le (T.le_upto hj))⟩

end Compare

variable (Q : Queue (fun i => w i * size i) K)

lemma location (h : Q.mass d = c*k) (hx : Overlaps Q.line i (Q.offset d) (Q.offset d+c*k)) :
    Q.phase i = d := by
  apply Q.at_phase
  rw [offset_succ,h]
  exact hx

lemma uniform (hc : 0 < c) (hk : 0 < k) (h : Q.mass d = c*k)
    (same : ∀ i, Q.phase i = d → size i = k) :
    Uniform w size Q.line (Q.offset d) c k := by
  refine ⟨hk,hc,?_,?_⟩
  · rw [← h,← Q.offset_succ]
    exact Q.offset_le _
  intro i hx
  have hi := Q.location h hx
  exact ⟨hi ▸ Q.line_start i,same i hi⟩

end
end Furedi.Outer.Rewire.Queue
