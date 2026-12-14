import RWMiddleDefs

/-!
# Integer boxes on a variable-width quantile grid

The executable test reads one linked list. The proof constructs a Grid
whose coordinates are the integer breakpoints multiplied by W. Only
the semantic proof uses random access to list entries.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1000000

variable {n m q h a b i k x y : ℕ} {f g : ℕ → ℕ} {T : AxisTable}

structure Cell where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Inhabited, Repr

def Cell.width (p : Cell) := p.y - p.x

def Cell.box (p : Cell) (h q : ℕ) : Box :=
  ⟨p.a,if p.b = 3*h+1 then q+1 else p.b,p.c,p.d⟩

def coord (T : AxisTable) (cells : List Cell) (i : ℕ) : ℕ :=
  match cells[i]? with
  | none => T.pop.hi
  | some p => p.x

def checkCell (T : AxisTable) (p : Cell) : Bool :=
  p.x ≤ p.y && p.a ≤ T.rmax && p.b ≤ T.rmax &&
  (T.rows p.a).hi ≤ p.x &&
  (p.b == T.rmax || p.y ≤ (T.rows (p.b+1)).lo) &&
  (p.c == T.cmin || (p.c ≤ T.cmax && (T.cols p.c).hi ≤ p.x)) &&
  p.d ≤ T.cmax &&
  (p.d == T.cmax || p.y ≤ (T.cols (p.d+1)).lo)

def checkChart (T : AxisTable) : ℕ → List Cell → Bool
  | x,[] => x == T.pop.hi
  | x,p::ps => p.x == x && checkCell T p && checkChart T p.y ps

variable {cells : List Cell} {p : Cell}

lemma origin (ok : checkChart T x cells) : coord T cells 0 = x := by
  cases cells with
  | nil =>
    change T.pop.hi = x
    exact (beq_iff_eq.mp ok).symm
  | cons p ps =>
    change p.x = x
    simp only [checkChart,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1.1

lemma at_cell (ok : checkChart T x cells) (hi : i < cells.length) :
    checkCell T cells[i] ∧ coord T cells i = cells[i].x ∧
      coord T cells (i+1) = cells[i].y := by
  induction cells generalizing i x with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [checkChart,Bool.and_eq_true] at ok
    cases i with
    | zero => exact ⟨ok.1.2,rfl,origin ok.2⟩
    | succ i => exact ih ok.2 (Nat.lt_of_succ_lt_succ hi)

def grid (T : AxisTable) (n h q : ℕ) (cells : List Cell) : Grid where
  N := cells.length
  S := S
  z e := coord T cells e * W n
  box e := (cells.getD e default).box h q
  full e := decide (coord T cells (e+1) ≤ T.pop.lo)

lemma grid_box (n h q : ℕ) (hi : i < cells.length) :
    (grid T n h q cells).box i = cells[i].box h q := by
  simp [grid,List.getD,hi]

lemma end_coord (T : AxisTable) (cells : List Cell) : coord T cells cells.length = T.pop.hi := by
  simp [coord]

lemma full_iff (ok : checkChart T x cells) (n h q : ℕ) (hi : i < cells.length) :
    (grid T n h q cells).full i ↔ cells[i].y ≤ T.pop.lo := by
  simp only [grid,decide_eq_true_eq,(at_cell ok hi).2.2]

lemma grid_width (ok : checkChart T x cells) (n h q : ℕ) (hi : i < cells.length) :
    (grid T n h q cells).width i = cells[i].width * W n := by
  simp only [Grid.width,grid,(at_cell ok hi).2.1,(at_cell ok hi).2.2,Cell.width,Nat.sub_mul]

namespace AxisTable.Sound
variable (H : T.Sound n q h f g)
include H

lemma rows_ok (hc : checkCell T p) :
    before f p.a * S ≤ p.x*W n ∧
    min (p.y*W n) (before f (q+2)*S) ≤ before f ((p.box h q).b+1)*S := by
  simp only [checkCell,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hla⟩,hhb⟩,_⟩,_⟩,_⟩ := hc
  refine ⟨(H.rows _ ha).2.trans (Nat.mul_le_mul_right _ hla),?_⟩
  simp only [Cell.box]
  split
  next => exact min_le_right _ _
  next hsent =>
    by_cases eq : p.b = T.rmax
    · have hend := H.rowEnd.resolve_left (by omega)
      rw [eq,hend]
      exact min_le_right _ _
    have hlt : p.b < T.rmax := by omega
    have he := hhb.resolve_left eq
    exact (min_le_left _ _).trans
      ((Nat.mul_le_mul_right _ he).trans (H.rows (p.b+1) hlt).1)

lemma cols_ok (hc : checkCell T p) :
    before g p.c * S ≤ p.x*W n ∧
    min (p.y*W n) (before g (h+2)*S) ≤ before g (p.d+1)*S := by
  simp only [checkCell,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_,hc⟩,hd⟩,he⟩ := hc
  constructor
  · rcases hc with hc|⟨hu,hv⟩
    · rw [hc,H.lower,zero_mul]
      exact Nat.zero_le _
    exact (H.cols _ hu).2.trans (Nat.mul_le_mul_right _ hv)
  by_cases eq : p.d = T.cmax
  · rw [eq,H.colEnd]
    exact min_le_right _ _
  exact (min_le_left _ _).trans
    ((Nat.mul_le_mul_right _ (he.resolve_left eq)).trans (H.cols (p.d+1) (by omega)).1)

lemma valid (same : before f (q+2) = before g (h+2)) (ok : checkChart T 0 cells) :
    (grid T n h q cells).Valid f g (q+2) (h+2) := by
  refine ⟨same,by exact (by decide : 0 < S),?_,?_,?_,?_,?_,?_⟩
  · change coord T cells 0 * W n = 0
    rw [origin ok,zero_mul]
  · intro e he
    obtain ⟨hc,hx,hy⟩ := at_cell ok he
    simp only [checkCell,Bool.and_eq_true,decide_eq_true_eq] at hc
    change coord T cells e * W n ≤ coord T cells (e+1) * W n
    rw [hx,hy]
    exact Nat.mul_le_mul_right _ hc.1.1.1.1.1.1.1
  · change _ ≤ coord T cells cells.length * W n
    rw [end_coord]
    exact H.pop.2
  · intro e _ hf
    change decide (coord T cells (e+1) ≤ T.pop.lo) = true at hf
    exact (Nat.mul_le_mul_right _ (of_decide_eq_true hf)).trans H.pop.1
  · intro e he _
    rw [grid_box _ _ _ he]
    have hs := H.rows_ok (at_cell ok he).1
    simp only [Grid.Axis,grid,(at_cell ok he).2.1,(at_cell ok he).2.2]
    exact hs
  intro e he _
  rw [grid_box _ _ _ he]
  have hs := H.cols_ok (at_cell ok he).1
  simp only [Grid.Axis,grid,(at_cell ok he).2.1,(at_cell ok he).2.2]
  exact hs

end AxisTable.Sound
end Furedi.Outer.Design.Middle
