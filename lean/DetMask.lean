import BooleanExtensions
import Mathlib.Data.Finset.SymmDiff

/-!
The eleven steps are part of a fourteen-cycle. Its two final positions
are the original upper and lower vertices. Letters 0 through 6 stand for
i, h, u, v, g, e, f, in that order. All certificates below are checked by
reduction in Lean's kernel.
-/
namespace Furedi.Det
open Finset
open scoped symmDiff

abbrev Letter := Fin 7
abbrev Slot := Fin 14
abbrev Step := Fin 11

def mask : Slot → Finset Letter
  | 0 => {0, 2, 4, 6}
  | 1 => {2, 4, 6}
  | 2 => {1, 2, 4, 6}
  | 3 => {1, 4, 6}
  | 4 => {1, 3, 4, 6}
  | 5 => {1, 3, 6}
  | 6 => {1, 3, 5, 6}
  | 7 => {1, 3, 5}
  | 8 => {0, 1, 3, 5}
  | 9 => {0, 3, 5}
  | 10 => {0, 2, 3, 5}
  | 11 => {0, 2, 5}
  | 12 => {0, 2, 4, 5}
  | _ => {0, 2, 4}

def isLow (t : Slot) : Prop := t.val % 2 = 1
instance (t : Slot) : Decidable (isLow t) := by unfold isLow; infer_instance

def before (j : Step) : Slot := ⟨j.val, by omega⟩
def after (j : Step) : Slot := ⟨j.val+1, by omega⟩
def lo (j : Step) := if isLow (before j) then before j else after j
def hi (j : Step) := if isLow (before j) then after j else before j
def fixed (j : Step) : Letter := ⟨j.val % 7, Nat.mod_lt _ (by decide)⟩

def spare : Finset Letter := {0,1,2,3}
def free (j : Step) : Finset Letter := univ.erase (fixed j)
def route : Finset Slot := {0,1,2,3,4,5,6,7,8,9,10,11}
def inner : Finset Slot := (route.erase 0).erase 11
def extra (b : Fin 3) : Finset Slot :=
  if b = 1 then {13} else if b = 2 then {12} else ∅
def other (j : Step) (b : Fin 3) : Finset Slot :=
  ((route.erase (lo j)).erase (hi j)) ∪ extra b

set_option maxHeartbeats 2000000

theorem mask_injective : Function.Injective mask := by
  exact (show ∀ i j : Slot, mask i = mask j → i = j by decide +kernel)

theorem mask_card : ∀ t : Slot, (mask t).card = if isLow t then 3 else 4 := by
  decide +kernel

theorem step_spec : ∀ j : Step,
    isLow (lo j) ∧ ¬ isLow (hi j) ∧ mask (lo j) ⊆ mask (hi j) ∧
    mask (lo j) ∆ mask (hi j) = {fixed j} ∧ lo j ∈ route ∧ hi j ∈ route := by
  decide +kernel

theorem inner_card :
    inner.card = 10 ∧ (inner.filter isLow).card = 5 := by decide +kernel

theorem other_card : ∀ (j : Step) (b : Fin 3),
    (other j b).card = (if b = 0 then 10 else 11) ∧
    ((other j b).filter isLow).card = (if b = 1 then 6 else 5) := by
  decide +kernel

theorem spare_card : spare.card = 4 := by decide +kernel

theorem free_card (j : Step) : (free j).card = 6 := by
  rw [free, card_erase_of_mem (mem_univ _)]
  simp

/-- A queried position needs the letters in its symmetric difference with
the reference position, except for the letters that are fixed in advance. -/
def support (L : Finset Letter) (a t : Slot) : Finset Letter :=
  (mask t ∆ mask a) ∩ L

/-- For a proper subset of the free letters, each supported query can be
charged to one of its own letters, with no repetitions. -/
def Sparse (L : Finset Letter) (a : Slot) (T : Finset Slot) : Prop :=
  ∀ K : Finset Letter, K ⊂ L → (T.filter fun t => support L a t ⊆ K).card ≤ K.card

private theorem sparse_of_key {L : Finset Letter} {a : Slot} {T : Finset Slot}
    (key : Slot → Letter)
    (hmem : ∀ t ∈ T, key t ∈ support L a t ∨ L ⊆ support L a t)
    (hinj : ∀ t u : Slot, key t = key u → t ≠ u → t ∈ T → u ∈ T →
      L ⊆ support L a t ∪ support L a u) :
    Sparse L a T := by
  intro K hK
  apply card_le_card_of_injOn key
  · intro t ht
    obtain ⟨ht,hsub⟩ := mem_filter.mp ht
    exact hsub (Or.resolve_right (hmem t ht) fun h => hK.2 (h.trans hsub))
  · intro t ht u hu htu
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    by_contra hn
    exact hK.2 ((hinj t u htu hn ht hu).trans (union_subset ht' hu'))

private def keyEnds (t : Slot) : Letter :=
  ⟨(if t.val ≤ 4 then t.val - 1 else t.val) % 7, Nat.mod_lt _ (by decide)⟩

theorem inner_sparse : Sparse spare 13 inner := by
  apply sparse_of_key keyEnds <;> decide +kernel

/-- Charge a slot to the last letter on a shorter arc from the fixed step. -/
private def keyStep (j : Step) (t : Slot) : Letter :=
  ⟨(if (t.val + 14 - j.val) % 14 ≤ 7 then t.val+6 else t.val) % 7,
    Nat.mod_lt _ (by decide)⟩

private theorem step_key_mem : ∀ j : Step, ∀ t : Slot, t ≠ lo j → t ≠ hi j →
    keyStep j t ∈ support (free j) (lo j) t := by
  decide +kernel

private theorem step_key_inj : ∀ (j : Step) (t u : Slot), keyStep j t = keyStep j u →
    t ≠ u → t ≠ lo j → t ≠ hi j → u ≠ lo j → u ≠ hi j →
    free j ⊆ support (free j) (lo j) t ∪ support (free j) (lo j) u := by
  decide +kernel

private theorem other_ne : ∀ (j : Step) (b : Fin 3) (t : Slot), t ∈ other j b →
    t ≠ lo j ∧ t ≠ hi j := by
  decide +kernel

theorem other_sparse (j : Step) (b : Fin 3) : Sparse (free j) (lo j) (other j b) := by
  apply sparse_of_key (keyStep j)
  · intro t ht
    exact Or.inl (step_key_mem j t (other_ne j b t ht).1 (other_ne j b t ht).2)
  · intro t u hkey hne ht hu
    exact step_key_inj j t u hkey hne (other_ne j b t ht).1 (other_ne j b t ht).2
      (other_ne j b u hu).1 (other_ne j b u hu).2

end Furedi.Det
