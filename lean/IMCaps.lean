import IMAdjusted
import RWFastAdjust

/-!
# Locating the useful ends of the four cumulative axes

An occupied class must have a strictly positive possible residual.
For a target in the low or high half, its cumulative position must
also allow it to be taken on that side of the split.
-/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

def lastHit (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if f (k+1) then k+1 else lastHit f k

def firstHit (f : ℕ → Bool) (k : ℕ) := k - lastHit (fun j => f (k-j)) k

lemma lastHit_le (f : ℕ → Bool) (k : ℕ) : lastHit f k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lastHit];split <;> omega

lemma hit_le_last {f : ℕ → Bool} (hi : i ≤ k) (e : f i) : i ≤ lastHit f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lastHit]
    split
    · exact hi
    rename_i h
    have : i ≠ k+1 := fun v => h (v ▸ e)
    exact ih (by omega)

lemma first_le_hit {f : ℕ → Bool} (hi : i ≤ k) (e : f i) : firstHit f k ≤ i := by
  have c := hit_le_last (f:=fun j => f (k-j)) (Nat.sub_le k i) (by
    dsimp only
    rwa [show k-(k-i)=i by omega])
  unfold firstHit
  omega

namespace Model
variable (A : Model h long) (V : ℕ → Adjust)

def rowOpen (i : ℕ) := decide ((A.target i).lo < (A.rods i).hi)
def colOpen (i : ℕ) := decide (2 ≤ i) && decide ((A.rods i).lo < (A.target i).hi)

def lowIndex := lastHit A.rowOpen (h/2)
def highIndex := firstHit (fun i => decide (h/2 < i) && A.rowOpen i) (3*h+1)

def lowGoalOpen (i : ℕ) :=
  A.colOpen i && decide ((A.columns V i).lo < (A.lowPop V).hi)
def highGoalOpen (i : ℕ) :=
  A.colOpen i && decide ((A.lowPop V).lo < (A.columns V (i+1)).hi)

def lowFirst := firstHit (A.lowGoalOpen V) (h+1)
def lowLast := lastHit (A.lowGoalOpen V) (h+1)
def highFirst := firstHit (A.highGoalOpen V) (h+1)
def highLast := lastHit A.colOpen (h+1)

def lowTable : AxisTable where
  rows := A.lowRows V
  cols := A.lowCols V
  pop := A.lowPop V
  rmax := A.lowIndex
  cmax := A.lowLast V
  cmin := A.lowFirst V

def highTable : AxisTable where
  rows k := if k ≤ A.highIndex then 0 else A.highRows V k
  cols := A.highCols V
  pop := A.highPop V
  rmax := 3*h+1
  cmax := A.highLast
  cmin := A.highFirst V

def process (V : ℕ → Adjust) : Processed := ⟨A.lowTable V,A.highTable V,A.additions⟩

end Model

def evaluate (h : ℕ) (long : Bool) (L U : ℕ) (R D : ℕ → Band) (p : Band) : Processed :=
  (Model.mk (h:=h) (long:=long) R D p).process (fastAdjustSum h (2*L-1) (2*U-1))

lemma Band.Holds.possible {I J : Band} (e : I.Holds n i) (g : J.Holds n j) (h : i < j) :
    I.lo < J.hi := lt_of_not_ge fun t => not_le_of_gt h (g.compare e t)

namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b)
include F

lemma row_open (hi : i ≤ 3*h) (g : 0 < (Reserve.middle h).rows F.base.book i) :
    A.rowOpen i := by
  unfold Reserve.rows Book.rawRows at g
  exact decide_eq_true ((F.toContext.target i).possible (F.toContext.rods hi) (by omega))

lemma col_open (g : 0 < (Reserve.middle h).cols F.base.book i) : A.colOpen i := by
  have s := F.last
  have t := F.tall
  have hi := (F.sorted.cols_active g).2
  rw [Model.colOpen,Bool.and_eq_true]
  have left := (F.sorted.cols_active g).1
  refine ⟨decide_eq_true ?_,?_⟩
  · by_contra! e
    have k : i=1 := by omega
    unfold Reserve.cols Book.rawCols at g
    rw [k,F.base.targets,F.base.main_one,F.base.rods_one,Nat.sub_self,Nat.zero_sub] at g
    omega
  unfold Reserve.cols Book.rawCols at g
  exact decide_eq_true ((F.toContext.rods (i:=i) (by omega)).possible
    (F.toContext.target i) (by omega))

lemma low_limit (g : 0 < F.sorted.axes.lowRod i) : i ≤ A.lowIndex := by
  have ga := F.above
  change 0 < (Reserve.middle h).lowRows F.base.book a i at g
  rw [Reserve.lowRows] at g
  split at g
  · exact hit_le_last (by omega) (F.row_open (by omega) g)
  omega

lemma high_limit (g : 0 < F.sorted.axes.highRod i) : A.highIndex ≤ i := by
  have a := F.below
  change 0 < (Reserve.middle h).highRows F.base.book b i at g
  rw [Reserve.highRows] at g
  split at g
  · by_cases k : i ≤ 3*h
    · apply first_le_hit (by omega)
      exact (Bool.and_eq_true _ _).mpr ⟨by simp;omega,F.row_open k g⟩
    unfold Model.highIndex firstHit
    omega
  omega

variable {V : ℕ → Adjust} (v : F.Adjusted V)
include v

lemma low_open (g : 0 < F.sorted.axes.lowGoal i) : i ≤ h+1 ∧ A.lowGoalOpen V i := by
  let Y := Reserve.middle h
  have c := Y.cols_split F.base.book a i
  change 0 < Y.lowCols F.base.book a i at g
  have p : 0 < Y.cols F.base.book i := by omega
  have hi := (F.sorted.cols_active p).2.trans F.last
  refine ⟨hi,(Bool.and_eq_true _ _).mpr ⟨F.col_open p,?_⟩⟩
  apply decide_eq_true
  apply (F.columns v (k:=i) (by have := F.tall;omega)).possible (F.lowPop v)
  unfold Reserve.lowCols takeFrom at g
  exact lt_of_not_ge (fun e => by
    change Y.lowCount F.base.book a ≤ before (Y.cols F.base.book) i at e
    unfold before at e
    omega)

lemma high_open (g : 0 < F.sorted.axes.highGoal i) : i ≤ h+1 ∧ A.highGoalOpen V i := by
  let Y := Reserve.middle h
  have c := Y.cols_split F.base.book a i
  change 0 < Y.highCols F.base.book a i at g
  have p : 0 < Y.cols F.base.book i := by omega
  have hi := (F.sorted.cols_active p).2.trans F.last
  refine ⟨hi,(Bool.and_eq_true _ _).mpr ⟨F.col_open p,?_⟩⟩
  apply decide_eq_true
  have hx := F.sorted.high_goal (i+1)
  rw [before_step F.sorted.axes.highGoal i] at hx
  apply (F.lowPop v).possible (F.columns v (k:=i+1) (by have := F.tall;omega))
  have gt : 0 < F.sorted.axes.highGoal i := g
  omega

end Frame

end Furedi.Outer.Design.Middle
