import RWFastCosts

/-! Packed prefix sums for the lower and upper supplementary charges. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 800000

lemma list_range_sum (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
    simp

namespace Digits
variable {f : ℕ → ℕ} {k m : ℕ}

lemma prefix_sum (ok : (pack (List.range m) id f).valid) (hk : k ≤ m) :
    (pack (List.range m) id f).prior k = ∑ i ∈ range k, f i := by
  rw [prior_eq ok,list_range_sum]
  exact before_filter f m k hk

end Digits

lemma Band.total_lo (f : ℕ → Band) (k : ℕ) :
    (Band.total f k).lo = ∑ i ∈ range k, (f i).lo := by
  induction k with
  | zero => simp [Band.total]
  | succ k ih => rw [Band.total,Band.lo_add,ih,sum_range_succ]

lemma Band.total_hi (f : ℕ → Band) (k : ℕ) :
    (Band.total f k).hi = ∑ i ∈ range k, (f i).hi := by
  induction k with
  | zero => simp [Band.total]
  | succ k ih => rw [Band.total,Band.hi_add,ih,sum_range_succ]

structure Aux where
  low : Digits
  high : Digits

namespace Aux

def build (P : Processed) (h : ℕ) : Aux :=
  let ds := List.range (Reserve.middle h).d₁
  ⟨Digits.pack ds id (fun i => (i+1) * (P.additions (i+1)).lo),
    Digits.pack ds id (fun i => (i+1) * (P.additions (i+1)).hi)⟩

def valid (A : Aux) := A.low.valid && A.high.valid

variable {P : Processed} {h k : ℕ}

lemma low_sum (v : (build P h).valid) (hk : k ≤ (Reserve.middle h).d₁) :
    (build P h).low.prior k = (extra P k).lo := by
  rw [extra,Band.total_lo]
  rw [valid,Bool.and_eq_true] at v
  exact Digits.prefix_sum v.1 hk

lemma high_sum (v : (build P h).valid) (hk : k ≤ (Reserve.middle h).d₁) :
    (build P h).high.prior k = (extra P k).hi := by
  rw [extra,Band.total_hi]
  rw [valid,Bool.and_eq_true] at v
  exact Digits.prefix_sum v.2 hk

end Aux
end Furedi.Outer.Design.Middle
