import HGBook

/-!
# Exact size and volume of the supplements

The only rounding in the per-length approximation comes from the
odd leftovers of the chosen types. The final cross pairs may use any
ordering of those leftovers.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def fixedAt (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  ∑ t ∈ range h, if t+long.toNat=i then singles n q h X long t else 0

def chosenAt (n q h X : ℕ) (long : Bool) (i : ℕ) :=
  ∑ t ∈ range h, if 2*t+1=i then inPairs n q h X long t else 0

def Book.extraVolume (A : Book n m q h long M U) :=
  ∑ i, A.extraQty i * (A.extra i).len long

lemma Book.volume_prefix (A : Book n m q h long M U) {d : ℕ}
    (hcap : ∀ i, d < i → A.additions i = 0) :
    (∑ i ∈ range (d+1), A.additions i * i) = A.extraVolume := by
  simp only [Book.additions,sum_mul]
  rw [sum_comm,Book.extraVolume]
  apply sum_congr rfl
  intro a _
  simp only [ite_mul,zero_mul,sum_ite_eq]
  split
  · rfl
  rename_i e
  have h := hcap (A.extra a |>.len long) (by rw [mem_range] at e;omega)
  unfold Book.additions at h
  have w := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h a (mem_univ _)
  rw [if_pos rfl] at w
  rw [w,zero_mul]

namespace Base
variable (D : Base n m q h X long)

theorem additions_error (i : ℕ) :
    2*D.book.additions i ≤ 2*fixedAt n q h X long i + chosenAt n q h X long i + h ∧
    2*fixedAt n q h X long i + chosenAt n q h X long i ≤ 2*D.book.additions i + h := by
  let v := ∑ t ∈ range h, if 2*t+1=i then twins n q h X long t else 0
  let c := ∑ a, if D.tip a true + D.tip a false + 1 = i then 1 else 0
  have hc : c ≤ h/2 := by
    have a : c ≤ crossPairs n q h X long := by
      unfold c
      have e := sum_le_card_nsmul univ
        (fun a => if D.tip a true+D.tip a false+1=i then 1 else 0) 1
        (fun _ _ => by dsimp only;split <;> omega)
      simpa only [nsmul_eq_mul,mul_one,card_univ,Cross,Fintype.card_fin] using e
    exact a.trans (cross_bound _ _ _ _ _)
  have e : 2*v ≤ chosenAt n q h X long i := by
    rw [chosenAt]
    unfold v
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    unfold twins
    split <;> omega
  have g : chosenAt n q h X long i ≤ 2*v+h := by
    have b : h = ∑ _ ∈ range h, 1 := by simp
    unfold v chosenAt
    rw [mul_sum]
    conv_rhs => rhs;rw [b]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    unfold twins
    split <;> omega
  have a : D.book.additions i = fixedAt n q h X long i + (v+c) := D.additions i
  omega

lemma cross_mass (f : ℕ → ℕ) :
    (∑ a, (f (D.tip a true) + f (D.tip a false))) =
      ∑ t ∈ range h, odds n q h X long t * f t := by
  have e := D.crossIso.sum_comp (fun i => f i.1.val)
  rw [Fintype.sum_prod_type,sum_items (fun t : Fin h => odds n q h X long t.val) (fun t => f t.val)] at e
  simp only [Fintype.sum_bool] at e
  rw [← Fin.sum_univ_eq_sum_range]
  exact e

include D in
lemma fixed_and_pairs :
    (∑ t ∈ range h, singles n q h X long t) + 2*extraPairs n q X =
      ∑ t ∈ range h, auxCount n q h X long t := by
  rw [← D.selected_total,← sum_add_distrib]
  exact sum_congr rfl (fun t _ => Nat.sub_add_cancel (inPairs_le _ _ _ _ _ _))

theorem volume_exact :
    D.book.extraVolume =
      (∑ t ∈ range h, auxCount n q h X long t * t) + extraPairs n q X +
        if long then ∑ t ∈ range h, singles n q h X long t else 0 := by
  change (∑ i, extraCount n q h X long i * (D.extraTile i).len long) = _
  rw [D.extra_sum (Tile.len long)]
  have e : (∑ t ∈ range h, auxCount n q h X long t * t) =
      (∑ t ∈ range h, singles n q h X long t*t) +
      (∑ t ∈ range h, twins n q h X long t*(t+t)) +
      (∑ t ∈ range h, odds n q h X long t*t) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [← switches_and_fixed]
    ring
  rw [e]
  have c := D.cross_mass id
  simp only [id_eq] at c
  have b := D.pairs_used
  cases long <;> simp only [Tile.len,if_true,Bool.false_eq_true,if_false,Nat.add_zero,mul_add,
    mul_one,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Cross,Fintype.card_fin] at c b ⊢
    <;> omega

theorem volume_lower {a : ℕ} (ha : a<h) (empty : ∀ t ≤ a, picked n q h t = 0) :
    (∑ t ∈ range (a+1), demand n q t * t) ≤ D.book.extraVolume + firstCount n q := by
  have e : (∑ t ∈ range (a+1), mainUse n q h X long t * t) ≤ firstCount n q := by
    have b (t) (ht : t ∈ range (a+1)) :
        mainUse n q h X long t * t ≤ if t=1 then firstCount n q else 0 := by
      rw [mainUse,empty t (Nat.le_of_lt_succ (mem_range.mp ht)),add_zero,initialOnes]
      split_ifs <;> subst_vars <;> simp
    apply (sum_le_sum b).trans
    rw [sum_ite_eq']
    split <;> omega
  have c : (∑ t ∈ range (a+1), demand n q t * t) =
      (∑ t ∈ range (a+1), mainUse n q h X long t*t) +
      (∑ t ∈ range (a+1), auxCount n q h X long t*t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [← add_mul,D.surplus_plus (by rw [mem_range] at ht;omega)]
  have g : (∑ t ∈ range (a+1), auxCount n q h X long t*t) ≤
      ∑ t ∈ range h, auxCount n q h X long t*t :=
    sum_le_sum_of_subset_of_nonneg (range_mono ha) (fun _ _ _ => Nat.zero_le _)
  rw [D.volume_exact]
  omega

theorem volume_upper {b : ℕ} (hb : b < h) (empty : ∀ t, b<t → t<h → auxCount n q h X long t = 0) :
    D.book.extraVolume ≤ (∑ t ∈ range (b+1), demand n q t*t) + W n := by
  have c : (∑ t ∈ range h, auxCount n q h X long t*t) =
      ∑ t ∈ range (b+1), auxCount n q h X long t*t := by
    symm
    apply sum_subset (range_mono hb)
    intro t ht he
    rw [mem_range] at ht he
    rw [empty t (by omega) ht,zero_mul]
  have a : (∑ t ∈ range (b+1), auxCount n q h X long t*t) ≤
      ∑ t ∈ range (b+1), demand n q t*t := by
    apply sum_le_sum
    intro t ht
    have e := D.surplus_plus (t:=t) (by rw [mem_range] at ht;omega)
    exact Nat.mul_le_mul_right _ (by omega)
  have := D.surplus_total
  have := D.fixed_and_pairs
  rw [D.volume_exact,c]
  split <;> omega

end Base

end Furedi.Outer.Design
