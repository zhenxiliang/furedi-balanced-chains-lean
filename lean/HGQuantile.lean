import HGCumulative

/-!
# Sorted integer coupling by overlap of cumulative intervals

The endpoint convention is half-open. It treats ties, missing classes
and the final partial class in exactly the same way. The matrix has
the prescribed margins and nondecreasing support.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {f g : ℕ → ℕ} {l : ℕ}

def overlap (f g : ℕ → ℕ) (i j : ℕ) :=
  min (before f (i+1)) (before g (j+1)) - max (before f i) (before g j)

lemma overlap_comm (f g : ℕ → ℕ) (i j : ℕ) : overlap f g i j = overlap g f j i := by
  rw [overlap,overlap,min_comm,max_comm]

lemma overlap_pos :
    0 < overlap f g i j ↔
      0 < f i ∧ 0 < g j ∧ before f i < before g (j+1) ∧ before g j < before f (i+1) := by
  rw [overlap,before_step,before_step]
  omega

lemma overlap_zero_left (e : f i = 0) : overlap f g i j = 0 := by
  have a := overlap_pos (f:=f) (g:=g) (i:=i) (j:=j)
  omega

lemma overlap_iff :
    0 < overlap f g i j ↔
      ∃ a, before f i ≤ a ∧ a < before f (i+1) ∧ before g j ≤ a ∧ a < before g (j+1) := by
  rw [overlap]
  constructor
  · intro h
    exact ⟨max (before f i) (before g j),by omega⟩
  rintro ⟨a,e⟩
  omega

lemma overlap_order (a : 0 < overlap f g i j) (b : 0 < overlap f g k l) (hi : i < k) :
    j ≤ l := by
  obtain ⟨_,_,_,a⟩ := overlap_pos.mp a
  obtain ⟨_,_,b,_⟩ := overlap_pos.mp b
  by_contra! h
  have c := before_mono f (show i+1 ≤ k from hi)
  have d := before_mono g (show l+1 ≤ j from h)
  omega

lemma before_overlap (f g : ℕ → ℕ) (i m : ℕ) :
    (∑ j ∈ range m, overlap f g i j) =
      min (before f (i+1)) (before g m) - min (before f i) (before g m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,overlap]
    have := before_mono f (show i ≤ i+1 by omega)
    have := before_mono g (show m ≤ m+1 by omega)
    omega

lemma before_pad (f : ℕ → ℕ) (hk : k ≤ m) (hf : ∀ t, k ≤ t → f t = 0) :
    before f m = before f k := by
  symm
  apply sum_subset (range_mono hk)
  intro i _ hi
  rw [mem_range] at hi
  exact hf i (by omega)

lemma overlap_row (ht : before f n = before g m) (hf : ∀ i, n ≤ i → f i = 0) (i : ℕ) :
    ∑ j ∈ range m, overlap f g i j = f i := by
  by_cases h : i < n
  · rw [before_overlap,← ht,min_eq_left (before_mono f h),
      min_eq_left (before_mono f h.le),before_step]
    omega
  have z := hf i (by omega)
  exact (sum_eq_zero fun j _ => overlap_zero_left z).trans z.symm

lemma overlap_col (ht : before f n = before g m) (hg : ∀ j, m ≤ j → g j = 0) (j : ℕ) :
    ∑ i ∈ range n, overlap f g i j = g j := by
  simp_rw [overlap_comm f g]
  exact overlap_row ht.symm hg j

lemma overlap_block (f g : ℕ → ℕ) (n m : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range m, overlap f g i j) = min (before f n) (before g m) := by
  simp_rw [before_overlap]
  exact prefix_diff (fun i => min (before f i) (before g m))
    (fun _ _ h => min_le_min (before_mono f h) le_rfl) (by simp) n

lemma before_left (f g : ℕ → ℕ) (m : ℕ) :
    before (fun i => f i-g i) m + before (fun i => min (f i) (g i)) m = before f m := by
  rw [← before_plus]
  apply sum_congr rfl
  intro i _
  dsimp only
  omega

lemma before_filter (f : ℕ → ℕ) (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range n, if i < k then f i else 0) = before f k := by
  rw [← sum_filter]
  have e : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range];omega
  rw [e]
  rfl

end Furedi.Outer.Design
