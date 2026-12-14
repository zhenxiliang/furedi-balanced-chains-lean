import RWReserve

/-!
# Arithmetic of the endpoint ranks

All cross-comparisons below are between potentially different rods.
The two bounds of a window depend on the demand length, never on an
eventual matching. The shallow-end bound for attaching tails is kept as
a separate hypothesis, including the ordinary high strips.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J S : Type} {b : R → ℕ} {q h : ℕ}

namespace Run

lemma first_rank (s : Run b q) (h : 0 < s.len) :
    (s.first h).rank + s.depth = q := by
  have := s.fits
  simp only [first,point_rank]
  omega

lemma last_rank (s : Run b q) (h : 0 < s.len) :
    (s.last h).rank + s.depth + s.len = q + 1 := by
  have := s.fits
  simp only [last,point_rank]
  omega

end Run

namespace Sweep
variable [Fintype J] [Fintype S] {D : Sweep b q J S} {j k : J}

lemma front_start (hj : 0 < D.need j) :
    (D.strip (D.beginBin j hj)).depth ≤ (D.front j).depth := by
  rw [front,dif_pos hj]
  exact Nat.le_add_right _ _

lemma front_at_seam (hj : 0 < D.rest j) :
    (D.front j).depth = (D.strip (D.beginBin j (D.need_pos hj))).depth := by
  rw [front,dif_pos (D.need_pos hj)]
  have he := D.seam hj
  unfold Line.stop at he
  simp only [Run.slice,he,Nat.sub_self,Nat.add_zero]

lemma back_at_seam (hj : 0 < D.rest j) :
    (D.back j).depth + D.rest j =
      (D.strip (D.endBin j hj)).depth + (D.strip (D.endBin j hj)).len := by
  have := D.need_fits (D.end_meets hj)
  have := D.add_rest j
  rw [back,dif_pos hj]
  simp only [Run.slice,D.end_start hj]
  omega

/-- depthFloor is a common lower bound on the starting depths of
supplies used as tails. cap d is an upper bound on the starting
depths of strips used for split length d. -/
structure Profile (D : Sweep b q J S) (h : ℕ) where
  depthFloor : ℕ
  cap : ℕ → ℕ
  small : ∀ j, D.need j < h
  upper : ∀ j, 0 < D.rest j → cap (D.need j) ≤ h+1
  window : ∀ j s, 0 < D.rest j → D.Meets j s →
    (D.strip s).depth ≤ cap (D.need j) ∧
    cap (D.need j) + D.need j + 8 ≤ (D.strip s).depth + (D.strip s).len
  short : ∀ j, D.cuts.attach j →
    (D.head j).depth + (D.head j).len ≤ h ∧
    (D.head j).depth + (D.head j).len + 8 ≤ depthFloor
  deep : ∀ j s, D.cuts.attach j → D.Meets j s → depthFloor ≤ (D.strip s).depth

namespace Profile
variable (H : D.Profile h)

include H

lemma split_high (hj : D.cuts.split j) :
    (D.cuts.front j).depth + (D.cuts.front j).len ≤ 2*h := by
  have hp := (D.split _).mp hj
  have hw := (H.window j _ hp (D.begin_meets (D.need_pos hp))).1
  have hu := H.upper j hp
  have := H.small j
  have := D.p_le j
  change (D.front j).depth + (D.front j).len ≤ 2*h
  rw [front_at_seam hp,D.front_len]
  omega

lemma split_gap (hj : D.cuts.split j) (hk : D.cuts.split k)
    (he : D.cuts.splitKey j = D.cuts.splitKey k) :
    (D.cuts.front k).depth + (D.cuts.front k).len + 8 ≤ (D.cuts.back j).depth := by
  have hp := (D.split _).mp hj
  have hp' := (D.split _).mp hk
  have hw := (H.window j _ hp (D.end_meets hp)).2
  have hw' := (H.window k _ hp' (D.begin_meets (D.need_pos hp'))).1
  have hb := back_at_seam hp
  simp only [Cuts.splitKey,cuts,front_len,back_len,Prod.mk.injEq] at he
  have hl : D.need k = D.need j := by rw [← D.add_rest k,← D.add_rest j,he.1,he.2]
  rw [hl] at hw'
  change (D.front k).depth + (D.front k).len + 8 ≤ (D.back j).depth
  rw [front_at_seam hp',D.front_len]
  have := D.add_rest j
  omega

lemma tail_high (hj : D.cuts.attach j) :
    (D.cuts.head j).depth + (D.cuts.head j).len ≤ h := (H.short j hj).1

lemma tail_gap (hj : D.cuts.attach j) (hk : D.cuts.attach k) :
    (D.cuts.head k).depth + (D.cuts.head k).len + 8 ≤ (D.cuts.front j).depth := by
  have hp := (D.attach j).mp hj
  exact (H.short k hk).2.trans ((H.deep j _ hj (D.begin_meets hp.2)).trans (front_start hp.2))

end Profile
end Sweep

end
end Furedi.Outer.Rewire
