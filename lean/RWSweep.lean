import RWSimple
import RWLine

/-!
# Cutting the supply strips by cumulative volume

Read each strip from deep to shallow on the volume line. The sites in
each resulting piece are still listed from shallow to deep in the
assembled word. A demand need only fit into each strip that it meets.
This local condition forces a demand to meet at most two strips.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J S : Type} {b : R → ℕ} {q : ℕ}

namespace Run

/-- Read n positions starting at coordinate x in a strip whose initial
volume coordinate is a. The first site in the word is the shallowest. -/
def slice (s : Run b q) (a x n : ℕ) (h₀ : a ≤ x) (h₁ : x+n ≤ a+s.len) : Run b q :=
  ⟨s.rod,s.depth + (a + s.len - (x+n)),n,by have := s.fits; omega⟩

def coord (s : Run b q) (a d : ℕ) : ℕ := a + s.len + s.depth - (d+1)

lemma slice_contains {s : Run b q} {a x n d : ℕ} {h₀ : a ≤ x} {h₁ : x+n ≤ a+s.len}
    (h : (s.slice a x n h₀ h₁).Contains d) :
    s.Contains d ∧ x ≤ s.coord a d ∧ s.coord a d < x+n := by
  simp only [slice,Contains,coord] at *
  omega

end Run

variable [Fintype J] [Fintype S]

structure Sweep (b : R → ℕ) (q : ℕ) (J S : Type) [Fintype J] [Fintype S] where
  head : J → Run b q
  strip : S → Run b q
  need : J → ℕ
  jobs : Line need
  stock : Line (fun s => (strip s).len)
  balance : ∑ j, need j = ∑ s, (strip s).len
  room : ∀ j s x, jobs.Holds j x → stock.Holds s x → need j ≤ (strip s).len

namespace Sweep

variable (D : Sweep b q J S) {j : J} {s : S} {x : ℕ}

def Meets (j : J) (s : S) : Prop := ∃ x, D.jobs.Holds j x ∧ D.stock.Holds s x

lemma need_fits (h : D.Meets j s) : D.need j ≤ (D.strip s).len := by
  obtain ⟨x,hx,hx'⟩ := h
  exact D.room j s x hx hx'

lemma within (h : x < D.jobs.stop j) : x < ∑ s, (D.strip s).len := by
  rw [← D.balance]
  exact h.trans_le (D.jobs.bounded j)

def beginBin (j : J) (h : 0 < D.need j) : S :=
  D.stock.find (D.jobs.start j) (D.within (j := j) (Nat.lt_add_of_pos_right h))

lemma begin_holds (h : 0 < D.need j) :
    D.stock.Holds (D.beginBin j h) (D.jobs.start j) :=
  D.stock.find_holds _

lemma begin_meets (h : 0 < D.need j) : D.Meets j (D.beginBin j h) :=
  ⟨D.jobs.start j,⟨le_rfl,Nat.lt_add_of_pos_right h⟩,D.begin_holds h⟩

/-- Number of sites in the first strip. -/
def p (j : J) : ℕ :=
  if h : 0 < D.need j then
    min (D.need j) (D.stock.stop (D.beginBin j h) - D.jobs.start j)
  else 0

def rest (j : J) : ℕ := D.need j - D.p j

lemma p_eq (h : 0 < D.need j) :
    D.p j = min (D.need j) (D.stock.stop (D.beginBin j h) - D.jobs.start j) :=
  dif_pos h

lemma p_le (j : J) : D.p j ≤ D.need j := by
  unfold p
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma p_pos (h : 0 < D.need j) : 0 < D.p j := by
  rw [D.p_eq h]
  exact lt_min h (Nat.sub_pos_of_lt (D.begin_holds h).2)

lemma add_rest (j : J) : D.p j + D.rest j = D.need j := Nat.add_sub_of_le (D.p_le j)

lemma first_bound (h : 0 < D.need j) :
    D.jobs.start j + D.p j ≤ D.stock.stop (D.beginBin j h) := by
  have := (D.begin_holds h).2
  rw [D.p_eq h]
  omega

lemma need_pos (h : 0 < D.rest j) : 0 < D.need j := by
  have := D.add_rest j
  omega

lemma seam (h : 0 < D.rest j) :
    D.stock.stop (D.beginBin j (D.need_pos h)) = D.jobs.start j + D.p j := by
  have := (D.begin_holds (D.need_pos h)).2
  have := D.p_eq (D.need_pos h)
  have := D.add_rest j
  omega

lemma more (h : 0 < D.rest j) : D.jobs.start j + D.p j < D.jobs.stop j := by
  have := D.add_rest j
  unfold Line.stop
  omega

def endBin (j : J) (h : 0 < D.rest j) : S :=
  D.stock.find (D.jobs.start j + D.p j) (D.within (D.more h))

lemma end_holds (h : 0 < D.rest j) :
    D.stock.Holds (D.endBin j h) (D.jobs.start j + D.p j) :=
  D.stock.find_holds _

lemma end_meets (h : 0 < D.rest j) : D.Meets j (D.endBin j h) :=
  ⟨_,⟨Nat.le_add_right _ _,D.more h⟩,D.end_holds h⟩

lemma end_start (h : 0 < D.rest j) :
    D.stock.start (D.endBin j h) = D.jobs.start j + D.p j := by
  have hm := D.end_holds h
  rw [← D.seam h] at hm ⊢
  have hl := D.begin_holds (D.need_pos h)
  exact D.stock.next (hl.1.trans_lt hl.2) hm

/-- The second strip has enough room. No third strip is needed. -/
lemma end_bound (h : 0 < D.rest j) :
    D.jobs.start j + D.p j + D.rest j ≤ D.stock.stop (D.endBin j h) := by
  have h₁ := D.need_fits (D.end_meets h)
  have h₂ := D.add_rest j
  unfold Line.stop
  rw [D.end_start h]
  exact Nat.add_le_add_left (show D.rest j ≤ (D.strip (D.endBin j h)).len by omega) _

def front (j : J) : Run b q :=
  if h : 0 < D.need j then
    (D.strip (D.beginBin j h)).slice (D.stock.start (D.beginBin j h))
      (D.jobs.start j) (D.p j) (D.begin_holds h).1 (D.first_bound h)
  else (D.head j).blank

def back (j : J) : Run b q :=
  if h : 0 < D.rest j then
    (D.strip (D.endBin j h)).slice (D.stock.start (D.endBin j h))
      (D.jobs.start j + D.p j) (D.rest j) (D.end_holds h).1 (D.end_bound h)
  else (D.head j).blank

@[simp] lemma front_len (j : J) : (D.front j).len = D.p j := by
  unfold front
  split
  · rfl
  next h => simp [Run.blank,p,h]

@[simp] lemma back_len (j : J) : (D.back j).len = D.rest j := by
  unfold back
  split
  · rfl
  next h => exact (Nat.eq_zero_of_not_pos h).symm

def cuts : Cuts b q J where
  head := D.head
  front := D.front
  back := D.back
  noBack j h := by
    rw [D.back_len]
    rw [D.front_len] at h
    exact Nat.eq_zero_of_not_pos (fun hp => (Nat.ne_of_gt (D.p_pos (D.need_pos hp))) h)

@[simp] lemma demand (j : J) : D.cuts.demand j = D.need j := by
  simp only [Cuts.demand,cuts,front_len,back_len,D.add_rest]

@[simp] lemma length (j : J) : D.cuts.len j = (D.head j).len + D.need j := by
  rw [Cuts.len,D.demand]
  rfl

@[simp] lemma split (j : J) : D.cuts.split j ↔ 0 < D.rest j := by
  simp only [Cuts.split,cuts,D.back_len]

@[simp] lemma attach (j : J) : D.cuts.attach j ↔ 0 < (D.head j).len ∧ 0 < D.need j := by
  simp only [Cuts.attach,cuts,D.front_len]
  exact and_congr_right (fun _ => ⟨fun h => lt_of_lt_of_le h (D.p_le j),D.p_pos⟩)

end Sweep
end
end Furedi.Outer.Rewire
