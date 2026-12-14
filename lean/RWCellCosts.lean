import RWMiddleCells

/-! Computable endpoint charges on a list of quantile cells. A stock
cell extending beyond the finite coordinate table can never be charged
a finite upper cost unless its starting rod length excludes it. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1200000

variable {n h q d k : ℕ} {T : AxisTable} {cs : List Cell}

def cost (cs : List Cell) (f : Cell → ℕ) := (cs.map f).sum

def beforeD (T : AxisTable) (cs : List Cell) (d : ℕ) :=
  cost cs (fun p => if p.y ≤ T.pop.lo then
    p.width * (if p.d-p.a < d then p.c-p.b else 0) else 0)

def throughD (cs : List Cell) (d : ℕ) :=
  cost cs (fun p => p.width * (if p.c-p.b ≤ d then p.d-p.a else 0))

def beforeS (cs : List Cell) (k : ℕ) :=
  cost cs (fun p => p.width * (if p.a < k then p.b-p.c else 0))

def throughS (T : AxisTable) (cs : List Cell) (k : ℕ) :=
  cost cs (fun p => if p.y ≤ T.pop.lo then
    p.width * (if p.d ≤ k then p.a-p.d else 0) else 0)

def lowOk (h : ℕ) (p : Cell) :=
  let Y := Reserve.middle h
  decide (p.b < 3*h+1 ∧ p.b + 8 ≤ Y.J ∧ Y.d₀ ≤ p.c-p.b ∧ p.d-p.a ≤ Y.d₁)

def safeEarly (h k : ℕ) (p : Cell) : Bool := decide (p.a < k → p.b < 3*h+1)

lemma cost_sum (cs : List Cell) (f : Cell → ℕ) :
    cost cs f = ∑ i : Fin cs.length, f (cs.get i) := by
  have e := List.map_ofFn cs.get f
  rw [List.ofFn_get] at e
  rw [cost,e,List.sum_ofFn]
  rfl

lemma cost_lower (ok : checkChart T 0 cs) (f : Box → ℕ) (g : Cell → ℕ)
    (he : ∀ p ∈ cs, (if p.y ≤ T.pop.lo then p.width * f (p.box h q) else 0) = g p) :
    (grid T n h q cs).lower f = cost cs g * W n := by
  rw [cost_sum,sum_mul,Grid.lower,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hi : i.val < cs.length := i.isLt
  rw [grid_width ok _ _ _ hi,grid_box _ _ _ hi,← he (cs.get i) (List.get_mem _ _)]
  rw [if_congr (full_iff ok _ _ _ hi) rfl rfl]
  change (if cs[i.val].y ≤ T.pop.lo then _ else _) =
    (if cs[i.val].y ≤ T.pop.lo then _ else _) * W n
  split
  · exact mul_right_comm _ _ _
  exact (zero_mul _).symm

lemma cost_upper (ok : checkChart T 0 cs) (f : Box → ℕ) (g : Cell → ℕ)
    (he : ∀ p ∈ cs, p.width * f (p.box h q) = g p) :
    (grid T n h q cs).upper f = cost cs g * W n := by
  rw [cost_sum,sum_mul,Grid.upper,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hi : i.val < cs.length := i.isLt
  rw [grid_width ok _ _ _ hi,grid_box _ _ _ hi,← he (cs.get i) (List.get_mem _ _)]
  exact mul_right_comm _ _ _

lemma beforeD_eq (ok : checkChart T 0 cs) (hl : cs.all (lowOk h)) (d : ℕ) :
    (grid T n h q cs).beforeLow d = beforeD T cs d * W n := by
  apply cost_lower ok
  intro p hp
  have he := (of_decide_eq_true (List.all_eq_true.mp hl p hp)).1
  simp only [Cell.box,Box.lowMin,Box.lowMax,if_neg (Nat.ne_of_lt he)]

lemma throughD_eq (ok : checkChart T 0 cs) (hl : cs.all (lowOk h)) (d : ℕ) :
    (grid T n h q cs).throughLow d = throughD cs d * W n := by
  apply cost_upper ok
  intro p hp
  have he := (of_decide_eq_true (List.all_eq_true.mp hl p hp)).1
  simp only [Cell.box,Box.lowMin,Box.lowMax,if_neg (Nat.ne_of_lt he)]

lemma beforeS_eq (ok : checkChart T 0 cs) (hs : cs.all (safeEarly h k)) :
    (grid T n h q cs).beforeHigh k = beforeS cs k * W n := by
  apply cost_upper ok
  intro p hp
  have he := of_decide_eq_true (List.all_eq_true.mp hs p hp)
  by_cases hk : p.a < k
  · simp only [Cell.box,Box.highMax,if_neg (Nat.ne_of_lt (he hk))]
  simp only [Cell.box,if_neg hk]

lemma throughS_eq (ok : checkChart T 0 cs) (k : ℕ) :
    (grid T n h q cs).throughHigh k = throughS T cs k * W n := by
  apply cost_lower ok
  intro p _
  rfl

end Furedi.Outer.Design.Middle
