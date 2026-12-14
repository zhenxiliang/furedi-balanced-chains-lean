import FTSound
import RWCost
import OXTemplate

/-!
# Certificates with direct transfers

Each moving group uses rods of length one as receivers. A receiver
takes a tail of length d from the associated donor class and carries
exactly the switch (0,d). Each donor retains its own positive prefix.
The two kinds of rod in a moving group are shorter than K-1, so they
can never have been created by shortening a longer rod.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}

structure Shift where
  count : ℕ
  amount : ℕ
  donor : Pattern

abbrev Shifts := List Shift
variable {T : Shifts}

def zoneTest (n u r : ℕ) : Bool :=
  124 ≤ u && 124 ≤ n-(u+1) && 44*n ≤ 100*u && 44*n ≤ 100*(n-(u+1)) &&
    r+4 ≤ u && 20 ≤ r && (r+20 ≤ n-(u+1) || n-(u+1)+20 ≤ r)

lemma zone_of_test (a : zoneTest n u r) : ExactFlow.SingleZone n u r := by
  simp only [zoneTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := a
  exact ⟨a,b,c,d,e,f,g⟩

namespace Shift

def receiver (w : Shift) : Pattern := ⟨.swap 0 w.amount,[]⟩
def src (long : Bool) (w : Shift) := w.donor.extent long + w.amount
def rank (q : ℕ) (long : Bool) (w : Shift) := q - w.donor.extent long
def middle (q : ℕ) (long : Bool) (w : Shift) := (w.rank q long + q - 1)/2

def test (n q h K : ℕ) (long : Bool) (w : Shift) : Bool :=
  let u := w.middle q long
  0 < w.amount && w.amount < h && 0 < w.donor.extent long &&
    w.src long + 2 ≤ K && w.donor.valid h long false &&
    64*chooseFast n (n/2) ≤ w.count*n^2 &&
    zoneTest n u (w.rank q long) && zoneTest n (n-(u+1)) (n-q)

structure Ok (n q h K : ℕ) (long : Bool) (w : Shift) : Prop where
  pos : 0 < w.amount
  small : w.amount < h
  head : 0 < w.donor.extent long
  short : w.src long + 2 ≤ K
  valid : w.donor.valid h long false
  many : 64*W n ≤ w.count*n^2
  low : ExactFlow.SingleZone n (w.middle q long) (w.rank q long)
  high : ExactFlow.SingleZone n (n-(w.middle q long+1)) (n-q)

lemma sound {w : Shift} (e : w.test n q h K long) : w.Ok n q h K long := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,chooseFast_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,j⟩ := e
  exact ⟨a,b,c,d,e,f,zone_of_test g,zone_of_test j⟩

lemma receiver_len (w : Shift) (long : Bool) : w.receiver.extent long = w.amount+1 := by
  simp [receiver,Pattern.extent,Pattern.parts,Tile.len]

lemma Ok.recipient {w : Shift} (e : w.Ok n q h K long) : w.receiver.valid h long false := by
  have a := e.small
  have b : 0 < h := by omega
  simp [receiver,Pattern.valid,Pattern.goodFirst,Tile.left,Tile.paired,Tile.right,Tile.fits,
    Tile.len,a,b]

def charge (long : Bool) (k : ℕ) (w : Shift) : ℕ :=
  (if w.src long = k then w.count else 0) + if 1=k then w.count else 0

def jobs (w : Shift) : Stock := [(w.count,w.donor),(w.count,w.receiver)]

end Shift

def debit (T : Shifts) (long : Bool) (k : ℕ) := (T.map (Shift.charge long k)).sum
def jobs (T : Shifts) : Stock := T.flatMap Shift.jobs

def movingCheck (n m q h K d : ℕ) (long : Bool) (s : Stock) (T : Shifts) : Bool :=
  let B := codeBase n
  let all := s ++ jobs T
  testParams n m q h K d long false && 279 ≤ n && T.length ≤ n^3 &&
    T.all (Shift.test n q h K long) && testStock h K long false all &&
    (List.range K).all (fun i =>
      copiesAt s long (i+1) + debit T long (i+1) == source n q K long (i+1)) &&
    st all (pcode 1) + fillerCode 1 n q K long + d < B &&
    st all (pcode B) + fillerCode B n q K long + d == poly B (target n q) h

structure Moving (n m q h K d : ℕ) (long : Bool) (s : Stock) (T : Shifts) : Prop where
  head : Header n m q h K d long false
  dim : 279 ≤ n
  few : T.length ≤ n^3
  shifts : ∀ w ∈ T, w.Ok n q h K long
  stock : testStock h K long false s
  cols : ∀ k, 1 ≤ k → k ≤ K → copiesAt s long k + debit T long k = source n q K long k
  items : ∀ t<h, tally n q K d long (s ++ jobs T) t = demand n q t

lemma moving_recover (hc : movingCheck n m q h K d long s T) :
    Moving n m q h K d long s T := by
  simp only [movingCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,j⟩,l⟩ := hc
  have z := header a
  refine ⟨z,b,c,fun w hw => Shift.sound (e w hw),?_,?_,
    extract_items (by omega) z.types f j l⟩
  · simp only [testStock,List.all_append,Bool.and_eq_true] at f
    exact f.1
  rintro (_|i) hi he
  · omega
  exact g i (List.mem_range.mpr he)

end Furedi.Outer.FiniteTable
