import OXInput
import RWSimple

/-!
# Finite tables of segment multiplicities

A tile carries one fixed request, two fixed requests or a switch.
Its first request is always the one used for the distinguished zero
on top of a rod. If the first ordinary tile has no zero, a length-zero
tile can be inserted in front of it.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

structure Params (n m q h : ℕ) : Prop where
  dim : 121 ≤ n
  odd : n = 2*m+1
  cut : q+h=m
  depth : 0<h
  low : 43*n ≤ 100*q
  near : 100*h^2 ≤ 49*n

def demand (n q t : ℕ) : ℕ :=
  if t=0 then n.choose (q+1) else n.choose (q+t+1) - n.choose (q+t)

inductive Tile where
  | one (x : ℕ)
  | swap (x y : ℕ)
  | two (x y : ℕ)
  deriving DecidableEq, Repr

namespace Tile

def left : Tile → ℕ
  | one x | swap x _ | two x _ => x

def right : Tile → ℕ
  | one _ => 0
  | swap _ y | two _ y => y

def paired : Tile → Bool
  | one _ => false
  | swap .. | two .. => true

def switch : Tile → Bool
  | swap .. => true
  | _ => false

def len (long : Bool) : Tile → ℕ
  | one x => x + if long then 1 else 0
  | swap x y => x + y + 1
  | two x y => x + y + 2 * (if long then 1 else 0)

def hits (t : ℕ) (w : Tile) : ℕ :=
  (if w.left = t then 1 else 0) + (if w.paired && w.right == t then 1 else 0)

def fits (h : ℕ) (w : Tile) : Bool := w.left < h && w.right < h

lemma switch_pair {w : Tile} (hw : w.switch) : w.paired := by
  cases w <;> simp [switch,paired] at *

lemma fits_iff {w : Tile} : w.fits h ↔ w.left < h ∧ w.right < h := by simp [fits]

end Tile

/-- The labels of the tiles do not depend on a later matching. -/
structure Slots (b : R → ℕ) (q : ℕ) (J : Type) where
  tile : J → Tile
  mark : J → Site b q
  start : R ↪ J

noncomputable section
namespace Slots

variable (S : Slots b q J)

abbrev Double := {j : J // (S.tile j).paired}
abbrev Switch := {j : J // (S.tile j).switch}
abbrev Label := J ⊕ S.Double

def slot : S.Label → J := Sum.elim id Subtype.val

def kind : S.Label → ℕ :=
  Sum.elim (fun j => (S.tile j).left) (fun j => (S.tile j.val).right)

def rep (a : S.Label) := S.mark (S.slot a)

def primary : R ↪ S.Label where
  toFun i := .inl (S.start i)
  inj' _ _ e := S.start.injective (Sum.inl.inj e)

def pairs : Inner.Pairs S.Switch S.Label where
  left := ⟨fun i => .inl i.val,fun _ _ e => Subtype.ext (Sum.inl.inj e)⟩
  right := ⟨fun i => .inr ⟨i.val,Tile.switch_pair i.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun d : S.Double => d.val) (Sum.inr.inj e))⟩
  disjoint _ _ e := Sum.noConfusion e

def token (j : J) : Rewire.Token S.Switch S.Label :=
  if h : (S.tile j).switch then .swap ⟨j,h⟩
  else if h : (S.tile j).paired then .two (.inl j) (.inr ⟨j,h⟩)
  else .one (.inl j)

def Fresh (t : ℕ) (j : J) : Prop :=
  ((S.tile j).left = t ∧ j ∉ Set.range S.start) ∨
    ((S.tile j).paired ∧ (S.tile j).right = t)

/-- A sufficient test for the special rank. In mode zero only the
second request of a top tile can use the top rank as an extra zero. -/
def Special : Prop :=
  (∀ j, S.Fresh 0 j → (S.mark j).rank < q) ∨
    (∀ j, S.Fresh 0 j →
      ((S.mark j).rank = q ∧ j ∈ Set.range S.start) ∨ (S.mark j).rank + 5 ≤ q)

def Unique : Prop :=
  ∀ t j k, S.Fresh t j → S.Fresh t k → S.mark j = S.mark k → j = k

end Slots
end

end Furedi.Outer.FiniteTable
