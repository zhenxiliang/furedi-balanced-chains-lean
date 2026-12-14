import RWCellCosts
import RWMiddleLoss
import RWDimension

/-! Integer tests for each demand length in a middle-range leaf.
The finite test operates on lists and natural numbers. Its soundness
theorem transports the inequalities back to the exact population scales.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def highOk (h : ℕ) (p : Cell) := decide ((Reserve.middle h).J ≤ p.c)
def emptyEarly (k : ℕ) (p : Cell) := decide (k ≤ p.a)
def emptyLate (k : ℕ) (p : Cell) := decide (p.d ≤ k)

structure Tables where
  low : List Cell
  high : List Cell

namespace Tables

def charts (T : Tables) (P : Processed) (h : ℕ) : Bool :=
  checkChart P.low 0 T.low && checkChart P.high 0 T.high &&
    T.low.all (lowOk h) && T.high.all (highOk h)

def early (T : Tables) (P : Processed) (h nlo nhi d k : ℕ) : Bool :=
  T.high.all (emptyEarly (k+d+8)) ||
    (T.high.all (safeEarly h (k+d+8)) &&
      beforeS T.high (k+d+8) + loss h nlo nhi ≤
        beforeD P.low T.low d + (extra P (d-1)).lo)

def late (T : Tables) (P : Processed) (d k : ℕ) : Bool :=
  T.high.all (emptyLate k) ||
    throughD T.low d + (extra P d).hi ≤ throughS P.high T.high k

def check (T : Tables) (P : Processed) (h nlo nhi d k : ℕ) : Bool :=
  let Y := Reserve.middle h
  Y.J+(Y.d₀-1) ≤ k && k ≤ h+1 && k+d+8 ≤ Y.K₀ && k+d+8 ≤ Y.J+Y.C d &&
    T.early P h nlo nhi d k && T.late P d k

def certify (T : Tables) (P : Processed) (h nlo nhi : ℕ) (cap : ℕ → ℕ) : Bool :=
  T.charts P h &&
  (List.range (Reserve.middle h).d₁).all (fun i => T.check P h nlo nhi (i+1) (cap (i+1)))

end Tables

noncomputable section

variable {n m q h nlo nhi d k x y v w : ℕ} {long : Bool} {M U : Type}
    [Fintype M] [Fintype U] {A : Book n m q h long M U}
    {F : Flow (Reserve.middle h) A} {Z : Axes F} {P : Processed} {T : Tables}

lemma early_real (he : x + v*S ≤ y + w*S) :
    (x:ℝ)/S ≤ (y:ℝ)/S + w - v := by
  have h : (x:ℝ)+v*(S:ℝ) ≤ (y:ℝ)+w*(S:ℝ) := by exact_mod_cast he
  have hs : (0:ℝ) < S := by norm_num [S]
  apply le_of_mul_le_mul_right _ hs
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
  linarith only [h]

lemma late_real (he : x + v*S ≤ y) :
    (x:ℝ)/S + v ≤ (y:ℝ)/S := by
  have h : (x:ℝ)+v*(S:ℝ) ≤ y := by exact_mod_cast he
  have hs : (0:ℝ) < S := by norm_num [S]
  apply le_of_mul_le_mul_right _ hs
  rw [add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
  exact h

namespace Processed.Sound
variable (C : P.Sound Z) (D : Domain n h nlo nhi)

include C D in
lemma early (ht : T.charts P h) (hd : d ∈ (Reserve.middle h).lengths)
    (ok : T.early P h nlo nhi d k) :
    Stratum.Early Z (grid P.low n h q T.low) (grid P.high n h q T.high) d d k := by
  simp only [Tables.early,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [Tables.charts,Bool.and_eq_true] at ht
  rcases ok with he|⟨hs,he⟩
  · left
    intro i hi _
    rw [grid_box _ _ _ hi]
    exact of_decide_eq_true (List.all_eq_true.mp he _ (List.getElem_mem hi))
  right
  rw [Stratum.lowerCut,beforeS_eq ht.1.1.2 hs,beforeD_eq ht.1.1.1 ht.1.2]
  apply early_real
  have hu := Nat.mul_le_mul_right (W n) he
  rw [add_mul,add_mul] at hu
  have hl := C.before_extra D hd
  omega

include C in
lemma late (ht : T.charts P h) (hd : d ∈ (Reserve.middle h).lengths)
    (ok : T.late P d k) :
    Stratum.Late Z (grid P.low n h q T.low) (grid P.high n h q T.high) d k := by
  simp only [Tables.late,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [Tables.charts,Bool.and_eq_true] at ht
  rcases ok with he|he
  · left
    intro i hi _
    rw [grid_box _ _ _ hi]
    exact of_decide_eq_true (List.all_eq_true.mp he _ (List.getElem_mem hi))
  right
  rw [Stratum.upperCut,throughD_eq ht.1.1.1 ht.1.2,throughS_eq ht.1.1.2]
  apply late_real
  have hu := Nat.mul_le_mul_right (W n) he
  rw [add_mul] at hu
  exact (Nat.add_le_add le_rfl (C.through_extra hd)).trans hu

include C in
lemma support (ht : T.charts P h) : F.Support := by
  simp only [Tables.charts,Bool.and_eq_true] at ht
  have low := C.low.valid Z.low_total ht.1.1.1
  have high := C.high.valid Z.high_total ht.1.1.2
  refine Z.support low high C.extras ?_ ?_
  · intro i hi _
    have he := of_decide_eq_true (List.all_eq_true.mp ht.1.2 _ (List.getElem_mem hi))
    rw [grid_box _ _ _ hi]
    simp only [Cell.box,Box.lowMin,Box.lowMax,if_neg (Nat.ne_of_lt he.1)]
    exact he.2
  intro i hi _
  rw [grid_box _ _ _ hi]
  exact of_decide_eq_true (List.all_eq_true.mp ht.2 _ (List.getElem_mem hi))

include C D in
def separate (ht : T.charts P h)
    (ok : ∀ d ∈ (Reserve.middle h).lengths, ∃ k, T.check P h nlo nhi d k) :
    F.Separate := by
  have hc := ht
  simp only [Tables.charts,Bool.and_eq_true] at hc
  apply Z.direct (C.low.valid Z.low_total hc.1.1.1) (C.high.valid Z.high_total hc.1.1.2)
  intro d hd
  obtain ⟨k,hk⟩ := ok d hd
  simp only [Tables.check,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,he⟩,hl⟩ := hk
  refine ⟨d,d,k,le_rfl,le_rfl,a,b,c,?_,C.early D ht hd he,C.late ht hd hl⟩
  intro t _ hd ht _
  rwa [le_antisymm ht hd]

include C D in
def checked (cap : ℕ → ℕ) (ok : T.certify P h nlo nhi cap) : F.Check := by
  rw [Tables.certify,Bool.and_eq_true,List.all_eq_true] at ok
  have e : ∀ d ∈ (Reserve.middle h).lengths, ∃ k, T.check P h nlo nhi d k := by
    intro d hd
    rw [Reserve.lengths,mem_Icc] at hd
    rcases d with _|i
    · omega
    exact ⟨_,ok.2 i (List.mem_range.mpr (by omega))⟩
  exact ((C.separate D ok.1 e).envelope Z.ordered).check (C.support ok.1)

end Processed.Sound
end
end Furedi.Outer.Design.Middle
