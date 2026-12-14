import HGCounts

/-! The two classes of unit main tiles and the apportioned positive types. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

abbrev Main (h : ℕ) := Bool ⊕ (Fin (h-1) × Bool)

def initial (long : Bool) : Tile := if long then .one 0 else .two 0 1

def mainTile (h : ℕ) (long : Bool) : Main h → Tile
  | .inl true => .swap 0 0
  | .inl false => initial long
  | .inr (t,true) => .swap 0 (t.val+1)
  | .inr (t,false) => .two 0 (t.val+1)

def mainCount (n q h X : ℕ) : Main h → ℕ
  | .inl true => firstPairs n q X
  | .inl false => firstCount n q - firstPairs n q X
  | .inr (t,true) => pickedPairs n q h X (t.val+1)
  | .inr (t,false) => pickedFixed n q h X (t.val+1)

def initialOnes (n q X : ℕ) (long : Bool) :=
  if long then 0 else firstCount n q - firstPairs n q X

def mainUse (n q h X : ℕ) (long : Bool) (t : ℕ) :=
  (if t=0 then n.choose q + firstPairs n q X else 0) +
  (if t=1 then initialOnes n q X long else 0) + picked n q h t

def mainSize (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  (if i=1 then firstCount n q else 0) +
    pickedPairs n q h X (i-1) + pickedFixed n q h X (i-2*long.toNat)

lemma hit_swap (i j t : ℕ) : (Tile.swap i j).hits t =
    (if i=t then 1 else 0) + if j=t then 1 else 0 := by
  simp [Tile.hits,Tile.left,Tile.right,Tile.paired]

lemma hit_two (i j t : ℕ) : (Tile.two i j).hits t = (Tile.swap i j).hits t := rfl

lemma hit_one (i t : ℕ) : (Tile.one i).hits t = if i=t then 1 else 0 := by
  simp [Tile.hits,Tile.left,Tile.paired]

lemma shifted_sum {f : ℕ → ℕ} (hz : f 0 = 0) (hf : ∀ t, h ≤ t → f t = 0) (a i : ℕ) :
    (∑ t ∈ range h, if t+a=i then f t else 0) = f (i-a) := by
  by_cases e : i < a
  · rw [Nat.sub_eq_zero_of_le e.le,hz]
    exact sum_eq_zero fun _ _ => if_neg (by omega)
  have b (t) : t+a=i ↔ t=i-a := by omega
  simp_rw [b,sum_ite_eq']
  split
  · rfl
  · rename_i hi
    rw [mem_range] at hi
    exact (hf _ (by omega)).symm

namespace Base
variable (D : Base n m q h X long)
include D

lemma main_fit (j : Main h) : (mainTile h long j).fits h := by
  have a := D.height
  rw [Tile.fits_iff]
  rcases j with (_|_)|⟨t,_|_⟩ <;> cases long <;>
    simp [mainTile,initial,Tile.left,Tile.right] <;> omega

omit D in
lemma main_zero (j : Main h) : (mainTile h long j).left = 0 := by
  rcases j with (_|_)|⟨t,_|_⟩ <;> cases long <;> rfl

omit D in
lemma main_positive (j : Main h) : 0 < (mainTile h long j).len long := by
  rcases j with (_|_)|⟨t,_|_⟩ <;> cases long <;> simp [mainTile,initial,Tile.len]

lemma parts_zero (ht : t ≤ 1) :
    pickedPairs n q h X t = 0 ∧ pickedFixed n q h X t = 0 := by
  have e := D.fixed_pair t
  rw [D.picked_zero ht] at e
  omega

lemma parts_end (ht : h ≤ t) :
    pickedPairs n q h X t = 0 ∧ pickedFixed n q h X t = 0 := by
  have e := D.fixed_pair t
  rw [D.picked_end ht] at e
  omega

lemma main_sum (f : Tile → ℕ) :
    (∑ i, mainCount n q h X i * f (mainTile h long i)) =
      firstPairs n q X * f (.swap 0 0) +
      (firstCount n q - firstPairs n q X)* f (initial long) +
      ∑ t ∈ range h, (pickedPairs n q h X t * f (.swap 0 t) +
        pickedFixed n q h X t * f (.two 0 t)) := by
  let g (t : ℕ) := pickedPairs n q h X t * f (.swap 0 t) + pickedFixed n q h X t * f (.two 0 t)
  have z : g 0 = 0 := by
    obtain ⟨a,b⟩ := D.parts_zero (Nat.zero_le 1)
    simp [g,a,b]
  have e := sum_range_succ' g (h-1)
  rw [Nat.sub_add_cancel D.params.depth,z,add_zero,
    ← Fin.sum_univ_eq_sum_range (fun i => g (i+1)) (h-1)] at e
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mainCount,mainTile]
  exact congrArg₂ (· + ·) rfl e.symm

lemma main_total : ∑ i, mainCount n q h X i = n.choose q := by
  have a := D.main_sum (fun _ => 1)
  have z : firstPairs n q X ≤ firstCount n q := min_le_right _ _
  simp only [mul_one,D.fixed_pair,D.picked_total] at a
  have := D.first_eq
  omega

lemma main_switches :
    (∑ i, mainCount n q h X i * switches (mainTile h long i)) =
      firstPairs n q X + mixedPairs n q X := by
  rw [D.main_sum]
  have z : switches (initial long) = 0 := by cases long <;> rfl
  simp only [z,show ∀ i j, switches (.swap i j) = 1 from fun _ _ => rfl,
    show ∀ i j, switches (.two i j) = 0 from fun _ _ => rfl,
    mul_one,mul_zero,add_zero,D.pair_total]

lemma main_hits (ht : t < h) :
    (∑ i, mainCount n q h X i * (mainTile h long i).hits t) = mainUse n q h X long t := by
  rw [D.main_sum (fun w => w.hits t)]
  have e : (∑ i ∈ range h, (pickedPairs n q h X i * (Tile.swap 0 i).hits t +
      pickedFixed n q h X i * (Tile.two 0 i).hits t)) =
      (if 0=t then n.choose (q-1) else 0) + picked n q h t := by
    simp_rw [hit_two,← add_mul,D.fixed_pair,hit_swap]
    simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_irrel,
      D.picked_total,sum_const_zero,sum_ite_eq',if_pos (mem_range.mpr ht)]
  rw [e,mainUse,hit_swap]
  have z : firstPairs n q X ≤ firstCount n q := min_le_right _ _
  have a := D.first_eq
  cases long <;> simp only [initial,initialOnes,if_true,Bool.false_eq_true,if_false,
    hit_two,hit_swap,hit_one] <;> split_ifs <;> omega

lemma main_sizes (i : ℕ) :
    (∑ a, if (mainTile h long a).len long = i then mainCount n q h X a else 0) =
      mainSize n q h X long i := by
  have e := D.main_sum (fun w => if w.len long = i then 1 else 0)
  have z : (initial long).len long = 1 := by cases long <;> rfl
  have b (t) : (Tile.two 0 t).len long = t+2*long.toNat := by
    cases long <;> simp [Tile.len]
  have c (t) : (Tile.swap 0 t).len long = t+1 := by simp [Tile.len]
  simp only [z,b,c,mul_ite,mul_one,mul_zero,sum_add_distrib,Nat.zero_add] at e
  rw [e,shifted_sum (D.parts_zero (Nat.zero_le 1)).1 (fun _ h => (D.parts_end h).1),
    shifted_sum (D.parts_zero (Nat.zero_le 1)).2 (fun _ h => (D.parts_end h).2),mainSize]
  have : firstPairs n q X ≤ firstCount n q := min_le_right _ _
  split_ifs <;> omega

end Base

end Furedi.Outer.Design
