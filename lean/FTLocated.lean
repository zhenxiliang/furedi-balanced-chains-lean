import FTAssignment

/-!
# Placement before the direct transfers

All donors use the prescribed initial subinterval. The one-site
receivers are precisely the heads waiting for a tail. A transferred
tail never overlaps the retained part of its donor.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}
variable {T : Shifts}
namespace Assignment
variable (E : Assignment n q K long s T) (D : Moving n m q h K d long s T)

def trim (r : Raw s T) (l : ℕ) : ℕ :=
  match r with
  | .inr (.inr _) => min l 1
  | _ => l

lemma trim_le (r : Raw s T) (l) : trim r l ≤ l := by
  rcases r with _|_|_ <;> simp [trim]

lemma trim_pos (r : Raw s T) {l} (hl : 0 < l) : 0 < trim r l := by
  rcases r with _|_|_ <;> simp [trim,hl]

def localSize (j : Cell E.row) : ℕ :=
  trim j.1 (((E.row j.1).tile j.2).len long)

def recv (i : Member T) : Cell E.row := firstCells E.row (taker s i)

include D in
lemma taker_head (i : Member T) (j : (E.row (taker s i)).Pos) :
    j = (E.row (taker s i)).head := by
  have a : (E.row (taker s i)).parts.length = 1 := by rw [(E.taker_info D i).1];rfl
  apply Fin.ext
  have b := j.isLt
  change j.val = 0
  omega

include D in
lemma recv_len (i : Member T) :
    (((E.row (taker s i)).tile (E.row (taker s i)).head).len long) = (group i).amount+1 := by
  rw [Pattern.tile_head,(E.taker_info D i).1]
  simp [Shift.receiver,Tile.len]

include D in
lemma recv_size (i : Member T) : E.localSize (E.recv i) = 1 := by
  change min (((E.row (taker s i)).tile (E.row (taker s i)).head).len long) 1 = 1
  rw [E.recv_len D]
  omega

include D in
lemma local_fits (j : Cell E.row) :
    (E.row j.1).offset long j.2.val + E.localSize j ≤ q+1-E.born j.1 := by
  rcases j with ⟨i|i|i,j⟩
  · exact ((E.row _).fits long j).trans_eq (E.local_len D i)
  · have c := (E.row (giver s i)).fits long j
    have e : (E.row (giver s i)).extent long ≤ q+1-E.born (giver s i) := by
      rw [(E.giver_info D i).1,(E.giver_info D i).2]
      omega
    exact c.trans e
  · change (E.row (taker s i)).offset long j.val + E.localSize ⟨taker s i,j⟩ ≤
      q+1-E.born (taker s i)
    rw [E.taker_head D i j,Pattern.offset_head,(E.taker_info D i).2]
    exact le_of_eq (by rw [zero_add]; exact E.recv_size D i)

def located : Located E.born q h long false E.row where
  run j := ⟨j.1,(E.row j.1).offset long j.2.val,E.localSize j,E.local_fits D j⟩
  valid := E.good D
  top i := ⟨rfl,Pattern.offset_head (E.row i) long⟩
  positive i _ h := trim_pos i h
  deep _ _ h := h
  separate := by
    rintro ⟨i,a⟩ ⟨k,c⟩ e v ha hc
    change i = k at e
    subst k
    simp only [Run.Contains,localSize] at ha hc
    rcases lt_trichotomy a c with h|rfl|h
    · have := Pattern.step_le long h
      have := trim_le i (((E.row i).tile a).len long)
      omega
    · rfl
    · have := Pattern.step_le long h
      have := trim_le i (((E.row i).tile c).len long)
      omega

def tail (i : Member T) : Run E.born q where
  rod := giver s i
  depth := (group i).donor.extent long
  len := (group i).amount
  fits := (E.giver_info D i).2.ge

lemma tail_disjoint (i : Member T) (j : Cell E.row)
    (e : ((E.located D).run j).rod = (E.tail D i).rod)
    (v) (hj : ((E.located D).run j).Contains v) (hi : (E.tail D i).Contains v) : False := by
  rcases j with ⟨r,j⟩
  change r = giver s i at e
  subst r
  have a := (E.row (giver s i)).fits long j
  have g : (E.row (giver s i)).extent long = (group i).donor.extent long :=
    congrArg (Pattern.extent long) (E.giver_info D i).1
  have b : v < (E.row (giver s i)).offset long j.val +
      ((E.row (giver s i)).tile j).len long := hj.2
  have c : (group i).donor.extent long ≤ v := hi.1
  omega

end Assignment

end Furedi.Outer.FiniteTable
