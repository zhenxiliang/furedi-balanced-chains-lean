import RWPeriodic

/-! Support of the actual demand slots and the unreserved strips.
A periodic donor has no further supply, whereas a rare donor leaves
a strip starting immediately after its dedicated job. -/
namespace Furedi.Outer.Design.Flow.Data
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    (D : F.Data) {i : F.Rod} {s : F.Strip}

include D in
lemma deficit (hi : 0 < F.credit i) :
    F.depth i + 8 ≤ Y.J ∧ Y.d₀ ≤ F.credit i ∧ F.credit i ≤ Y.d₁ := by
  rcases i with i|(t|t)
  · change 0 < i.2.1.val - i.1.val at hi
    have he := D.check.low i.1.val i.1.isLt i.2.1.val i.2.1.isLt
      (Nat.zero_lt_of_lt i.2.2.isLt) (by omega)
    exact ⟨(Nat.add_le_add_right (min_le_left _ _) _).trans he.1,he.2⟩
  · have hd := mem_Icc.mp t.1.property
    have hp := Nat.zero_lt_of_lt t.2.isLt
    have hs := D.good.space
    unfold Reserve.receivers at hp
    simp only [credit,depth,orig,goal]
    split at hp <;> omega
  have h := Reserve.pin_fits D.good A t.1.val
  change 0 < Y.J - Y.donorLength n A.additions t.1.val at hi
  omega

include D in
lemma max_demand (j : F.Job) : F.demand j ≤ Y.d₁ := by
  rcases j with i|(t|t)
  · by_cases hc : 0 < F.credit i
    · exact (D.deficit hc).2.2
    exact (Nat.eq_zero_of_not_pos hc).trans_le (Nat.zero_le _)
  · exact Nat.le_of_lt_succ t.1.isLt
  exact (mem_Icc.mp t.1.property).2

include D in
lemma ordinary_strip (hs : F.stockPhase s = 0) (hp : 0 < F.size s) :
    F.Source (F.orig s.1) (F.start s) ∧ F.start s + F.size s = F.orig s.1 := by
  rcases s with ⟨i,z⟩
  cases z
  · rcases i with i|(t|t)
    · exact (Nat.lt_irrefl 0 hp).elim
    · exact (Nat.lt_irrefl 0 hp).elim
    exact (Nat.ne_of_gt (show 0 < t.1.val from (mem_Icc.mp t.1.property).1) hs).elim
  have htip : F.start (i,true) + F.size (i,true) = F.orig i := by
    change 0 < F.orig i - F.start (i,true) at hp
    exact Nat.add_sub_of_le (by omega : F.start (i,true) ≤ F.orig i)
  refine ⟨?_,htip⟩
  rcases i with i|(t|t)
  · left
    simp only [Flow.size,Flow.start,depth,orig,goal,pin,if_true,add_zero] at hp ⊢
    have h : i.2.1.val < i.1.val := by omega
    rw [min_eq_right h.le]
    exact ⟨i.1.isLt,i.2.1.isLt,Nat.zero_lt_of_lt i.2.2.isLt,h⟩
  · simp only [Flow.size,Flow.start,depth,orig,goal,pin,if_true,add_zero] at hp
    omega
  have hb := Reserve.pin_fits D.good A t.1.val
  simp only [Flow.size,Flow.start,depth,orig,goal,pin,if_true,
    min_eq_right (show Y.J ≤ Y.donorLength n A.additions t.1.val by omega)] at hp ⊢
  have hn : ¬Y.periodic n A.additions t.1.val := by
    intro he
    rw [Reserve.donorLength,Reserve.pin,if_pos he,if_pos he] at hp
    omega
  have e := Nat.zero_lt_of_lt t.2.isLt
  rw [Reserve.donors,if_neg hn] at e
  rw [Reserve.donorLength,Reserve.pin,if_neg hn,if_neg hn] at hp ⊢
  exact Or.inr ⟨t.1.val,t.1.property,by rwa [Reserve.rare,if_neg hn],rfl,rfl,by omega⟩

include D in
lemma ordinary_deep (hs : F.stockPhase s = 0) (hp : 0 < F.size s) :
    Y.J ≤ F.start s := by
  have h := (D.ordinary_strip hs hp).1
  rcases h with ⟨hi,hl,he,hk⟩|⟨t,_,_,_,hw,_⟩
  · exact D.check.high _ hi _ hl he hk
  omega

def ranges : LengthRanges D.blocks (copies n) where
  lo := Y.d₀
  hi := Y.d₁
  extent := Y.C
  short j := (D.need j).trans_le (D.max_demand j)
  lower i hi := by
    rw [D.need] at hi ⊢
    exact (D.deficit (i := i) hi).2.1
  regular d hd hl hu :=
    ⟨D.jobs.offset d,D.period (mem_Icc.mpr ⟨hd,hu⟩) (Or.inl hl),
      D.main_test (mem_Icc.mpr ⟨hd,hu⟩) hl⟩
  small d hd hl := by
    have he : d ∈ Y.lengths := mem_Icc.mpr ⟨hd,hl.le.trans D.good.nonempty⟩
    by_cases hp : Y.periodic n A.additions d
    · exact Or.inl ⟨_,D.period he hp⟩
    exact Or.inr (D.dedicated he hp)

end
end Furedi.Outer.Design.Flow.Data
