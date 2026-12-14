import HGCumulative

/-! Real error bounds for integer apportionment. The two opposing
cumulative floor errors give an error below one for the entire prefix. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def share (n q X : ℕ) : ℝ := (mixedPairs n q X : ℝ) / n.choose (q-1)
def blend (r a b : ℝ) := r*a + (1-r)*b

def targetMix (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  blend (share n q X) (picked n q h (i-1)) (picked n q h (i-2*long.toNat))

def prefixMix (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  (trailing n q i:ℝ) + blend (share n q X)
    (mainBefore n q h i) (mainBefore n q h (i+1-2*long.toNat)) - n.choose (q-1)

lemma blend_bounds {r a b : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    min a b ≤ blend r a b ∧ blend r a b ≤ max a b := by
  have s : 0 ≤ 1-r := by linarith
  unfold blend
  constructor
  · have e := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) hr)
      (mul_le_mul_of_nonneg_left (min_le_right a b) s)
    linarith only [e]
  have e := add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) hr)
    (mul_le_mul_of_nonneg_left (le_max_right a b) s)
  linarith only [e]

lemma lower_fraction (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < ((a/b:ℕ):ℝ) + 1 := by
  refine ⟨Nat.cast_div_le,?_⟩
  rw [div_lt_iff₀' (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.lt_mul_div_succ a hb

namespace Base
variable (D : Base n m q h X long)
include D

lemma share_bounds : 0 ≤ share n q X ∧ share n q X ≤ 1 := by
  rw [share]
  refine ⟨by positivity,(div_le_one (Nat.cast_pos.mpr D.pool_pos)).mpr ?_⟩
  exact_mod_cast (show mixedPairs n q X ≤ n.choose (q-1) from min_le_left _ _)

lemma share_eq :
    share n q X = min 1 (((exchange n X - firstCount n q:ℕ):ℝ) / n.choose (q-1)) := by
  have p : (0:ℝ) < n.choose (q-1) := Nat.cast_pos.mpr D.pool_pos
  rw [share,mixedPairs,Nat.cast_min,← min_div_div_right p.le,div_self p.ne']

lemma pair_before_error (t : ℕ) :
    (pairBefore n q h X t:ℝ) ≤ share n q X * mainBefore n q h t ∧
      share n q X * mainBefore n q h t < (pairBefore n q h X t:ℝ)+1 := by
  have a := lower_fraction (mainBefore n q h t * mixedPairs n q X) _ D.pool_pos
  rw [Nat.cast_mul] at a
  rw [pairBefore,share,div_mul_eq_mul_div,mul_comm (mixedPairs n q X:ℝ)]
  exact a

lemma picked_pair_error (t : ℕ) :
    |(pickedPairs n q h X t:ℝ) - share n q X * picked n q h t| < 1 := by
  rw [pickedPairs,picked,Nat.cast_sub (D.pair_mono (Nat.le_succ t)),
    Nat.cast_sub (D.before_mono (Nat.le_succ t)),abs_lt]
  obtain ⟨a,b⟩ := D.pair_before_error t
  obtain ⟨c,d⟩ := D.pair_before_error (t+1)
  constructor <;> linarith only [a,b,c,d]

lemma picked_fixed_error (t : ℕ) :
    |(pickedFixed n q h X t:ℝ) - (1-share n q X) * picked n q h t| < 1 := by
  rw [pickedFixed,Nat.cast_sub (D.pair_le t),abs_lt]
  obtain ⟨a,b⟩ := abs_lt.mp (D.picked_pair_error t)
  constructor <;> linarith only [a,b]

lemma target_error (hi : 2 ≤ i) :
    |(D.book.targets i:ℝ) - targetMix n q h X long i| < 2 := by
  rw [D.targets,mainSize,if_neg (by omega),zero_add,Nat.cast_add,targetMix,blend,abs_lt]
  obtain ⟨a,b⟩ := abs_lt.mp (D.picked_pair_error (i-1))
  obtain ⟨c,d⟩ := abs_lt.mp (D.picked_fixed_error (i-2*long.toNat))
  constructor <;> linarith only [a,b,c,d]

lemma prefix_error (hi : 0 < i) :
    |(psi n q h X long i:ℝ) - prefixMix n q h X long i| < 1 := by
  rw [D.psi_formula hi,prefixMix,blend,abs_lt]
  push_cast
  obtain ⟨a,b⟩ := D.pair_before_error i
  obtain ⟨c,d⟩ := D.pair_before_error (i+1-2*long.toNat)
  constructor <;> linarith only [a,b,c,d]

lemma step_error (hi : 2 ≤ i) :
    |((D.book.targets (i+1):ℝ) - D.book.targets i) -
      (targetMix n q h X long (i+1) - targetMix n q h X long i)| < 4 := by
  obtain ⟨a,b⟩ := abs_lt.mp (D.target_error hi)
  obtain ⟨c,d⟩ := abs_lt.mp (D.target_error (Nat.le_succ_of_le hi))
  rw [abs_lt]
  constructor <;> linarith only [a,b,c,d]

end Base

end Furedi.Outer.Design
