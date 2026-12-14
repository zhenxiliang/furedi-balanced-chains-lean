import RWLabels

/-!
# From row counts and a label book to a populated plan

The original length determines the birth rank. Telescoping its exact
histogram supplies every lower layer in the inventory. The equivalences
chosen by length preserve the full tile census.
-/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n m q h r d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve

lemma pin_fits (G : Y.Good q) (A : Book n m q h long M U) (d : ℕ) :
    Y.J + Y.pin A d ≤ Y.donorLength n A.additions d := by
  have := G.rare
  unfold pin donorLength
  split
  · exact le_rfl
  next hn =>
    have := mt (fun h : Y.d₀ ≤ d => Or.inl h : Y.d₀ ≤ d → Y.periodic n A.additions d) hn
    omega

lemma pin_pos (G : Y.Good q) (A : Book n m q h long M U) (hd : d ∈ Y.lengths) :
    0 < Y.pin A d := by
  have := (G.strips d hd).1
  have := (mem_Icc.mp hd).1
  unfold pin
  split <;> omega

end Reserve

namespace Flow
variable (F : Flow Y A)

def birth (i : F.Rod) := q+1-F.orig i

lemma original (i : F.Rod) : q+1-F.birth i = F.orig i :=
  Nat.sub_sub_self (F.orig_bounds i).2

lemma births (hr : r ≤ q) :
    (∑ i, if F.birth i = r then 1 else 0 : ℕ) =
      n.choose r - if r = 0 then 0 else n.choose (r-1) := by
  have e (i : F.Rod) : F.birth i = r ↔ F.orig i = q+1-r := by
    have := F.orig_bounds i
    unfold birth
    omega
  simp only [e,F.orig_count,rods,if_pos (show 0 < q+1-r ∧ q+1-r ≤ q+1 by omega)]
  rw [show q+1-(q+1-r) = r by omega,show q-(q+1-r) = r-1 by omega]
  split_ifs <;> omega

lemma live_count (hq : q ≤ n/2) (hr : r ≤ q) :
    (∑ i, if F.birth i ≤ r then 1 else 0 : ℕ) = n.choose r := by
  induction r with
  | zero => simpa using F.births (Nat.zero_le q)
  | succ r ih =>
    have ident (i : F.Rod) : (if F.birth i ≤ r+1 then 1 else 0 : ℕ) =
        (if F.birth i ≤ r then 1 else 0) + (if F.birth i = r+1 then 1 else 0) := by
      split_ifs <;> omega
    rw [sum_congr rfl (fun i _ => ident i),sum_add_distrib,ih (by omega),F.births hr,
      if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    have := Nat.choose_le_succ_of_lt_half_left (r := r) (n := n) (by omega)
    omega

def main : F.Rod ≃ Items A.mainQty := F.match_main.choose

lemma main_len (i : F.Rod) : (A.main (F.main i).1).len long = F.goal i :=
  F.match_main.choose_spec i

lemma goal_pos (i : F.Rod) : 0 < F.goal i :=
  (A.positive _).trans_eq (F.main_len i)

lemma depth_pos (i : F.Rod) : 0 < F.depth i :=
  lt_min (F.orig_bounds i).1 (F.goal_pos i)

lemma depth_pin (G : Y.Good q) (i : F.Rod) :
    F.pin i ≤ F.orig i - F.goal i := by
  rcases i with i|(t|t)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  exact Nat.le_sub_of_add_le' (Reserve.pin_fits G A t.1.val)

def counts : Counts F.Rod (Y.Supplement A) where
  rods _ := 1
  extras _ := 1
  present := by
    obtain ⟨r⟩ := F.present
    exact ⟨⟨r,⟨0,Nat.zero_lt_one⟩⟩⟩

@[simp] lemma job_qty (j : F.Job) : F.counts.jobQty j = 1 := by cases j <;> rfl

@[simp] lemma strip_qty (s : F.Strip) : F.counts.stripQty s = 1 := rfl

/-- All remaining conditions on the numerical matrix and the choice
of parameters. -/
structure Data (F : Flow Y A) where
  params : Params n m q h
  space : n.choose (q+1) ≤ n.choose q + n.choose (q-5)
  good : Y.Good q
  check : F.Check

namespace Data
variable {F} (D : F.Data)

def extra : Y.Supplement A ≃ Items A.extraQty := (F.match_extra D.check).choose

lemma extra_len (i : Y.Supplement A) :
    (A.extra (D.extra i).1).len long = Y.extraLen A i :=
  (F.match_extra D.check).choose_spec i

def plan : Plan F.birth q (Y.Supplement A) long where
  tile := Sum.elim (fun i => A.main (F.main i).1) (fun a => A.extra (D.extra a).1)
  born i := by unfold birth; have := F.orig_bounds i; omega
  zero i := A.zero _
  positive i := A.positive _
  anchor := Classical.choice F.present
  pin := F.pin
  fits i := by rw [F.original]; exact (F.main_len i).symm ▸ F.depth_pin D.good i

lemma scores (f : Tile → ℕ) :
    ∑ j, F.counts.jobQty j * f (D.plan.tile j) =
      (∑ i, A.mainQty i * f (A.main i)) + ∑ i, A.extraQty i * f (A.extra i) := by
  rw [Fintype.sum_sum_type]
  simp only [F.job_qty,one_mul,plan,Sum.elim_inl,Sum.elim_inr]
  exact congrArg₂ (· + ·)
    ((Equiv.sum_comp F.main (fun t => f (A.main t.1))).trans
      (sum_items A.mainQty (fun i => f (A.main i))))
    ((Equiv.sum_comp D.extra (fun t => f (A.extra t.1))).trans
      (sum_items A.extraQty (fun i => f (A.extra i))))

lemma totals : Totals D.plan F.counts n m h := by
  refine ⟨D.params,?_,?_,?_,?_,D.space⟩
  · intro r hr
    exact F.live_count (by have := D.params.cut; have := D.params.odd; omega) hr
  · rintro (i|t)
    · exact A.mainFit _
    exact A.extraFit _
  · intro t ht
    exact (D.scores (fun w => w.hits t)).trans (A.hits t ht)
  rw [D.scores switches]
  exact A.pairs

end Data
end Flow
end
end Furedi.Outer.Design
