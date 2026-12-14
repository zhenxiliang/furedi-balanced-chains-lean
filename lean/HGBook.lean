import HGExtra

/-!
# Actual main and supplemental tile tables

Within each chosen supplementary type use as many equal-type pairs as
possible. At most one request of that type remains for the cross-type
pairs. An arbitrary ordering of those remaining requests suffices.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

abbrev Ends (n q h X : ℕ) (long : Bool) :=
  Items (fun t : Fin h => odds n q h X long t.val)

abbrev Cross (n q h X : ℕ) (long : Bool) := Fin (crossPairs n q h X long)

abbrev Supplement (n q h X : ℕ) (long : Bool) :=
  Fin h ⊕ (Fin h ⊕ Cross n q h X long)

def extraCount (n q h X : ℕ) (long : Bool) : Supplement n q h X long → ℕ
  | .inl t => singles n q h X long t.val
  | .inr (.inl t) => twins n q h X long t.val
  | .inr (.inr _) => 1

namespace Base
variable (D : Base n m q h X long)

def crossIso : (Cross n q h X long × Bool) ≃ Ends n q h X long :=
  Fintype.equivOfCardEq (by
    simp only [Cross,Ends,Items,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_sigma,Fintype.card_fin]
    rw [mul_comm,D.cross_even,← Fin.sum_univ_eq_sum_range])

def tip (a : Cross n q h X long) (side : Bool) := (D.crossIso (a,side)).1.val

lemma tip_lt (a : Cross n q h X long) (side : Bool) : D.tip a side < h :=
  (D.crossIso (a,side)).1.isLt

lemma tip_selected (a : Cross n q h X long) (side : Bool) :
    0 < inPairs n q h X long (D.tip a side) := by
  let e := D.crossIso (a,side)
  have b : 0 < odds n q h X long (D.tip a side) := Nat.zero_lt_of_lt e.2.isLt
  unfold odds at b
  omega

def extraTile : Supplement n q h X long → Tile
  | .inl t => .one t.val
  | .inr (.inl t) => .swap t.val t.val
  | .inr (.inr a) => .swap (D.tip a true) (D.tip a false)

lemma extra_fit (j : Supplement n q h X long) : (D.extraTile j).fits h := by
  have p := D.height
  rw [Tile.fits_iff]
  rcases j with t|t|a
  · exact ⟨t.isLt,by change 0<h;omega⟩
  · exact ⟨t.isLt,t.isLt⟩
  exact ⟨D.tip_lt _ _,D.tip_lt _ _⟩

lemma extra_sum (f : Tile → ℕ) :
    (∑ i, extraCount n q h X long i * f (D.extraTile i)) =
      (∑ t ∈ range h, singles n q h X long t * f (.one t)) +
      ((∑ t ∈ range h, twins n q h X long t * f (.swap t t)) +
      ∑ a, f (.swap (D.tip a true) (D.tip a false))) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [extraCount,extraTile,one_mul]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]

lemma cross_hits (ht : t<h) :
    (∑ a, (Tile.swap (D.tip a true) (D.tip a false)).hits t) =
      odds n q h X long t := by
  let f (i : Fin h) := if i.val=t then 1 else 0
  have e := D.crossIso.sum_comp (fun i => f i.1)
  rw [Fintype.sum_prod_type,sum_items _ f] at e
  simp only [Fintype.sum_bool,f,mul_ite,mul_one,mul_zero] at e
  rw [Fin.sum_univ_eq_sum_range (fun i => if i=t then odds n q h X long i else 0),
    sum_ite_eq',if_pos (mem_range.mpr ht)] at e
  simp only [hit_swap,tip]
  exact e

lemma extra_hits (ht : t<h) :
    (∑ i, extraCount n q h X long i * (D.extraTile i).hits t) =
      auxCount n q h X long t := by
  rw [D.extra_sum (fun w => w.hits t),D.cross_hits ht]
  simp only [hit_one,hit_swap,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',if_pos (mem_range.mpr ht)]
  have := switches_and_fixed n q h X long t
  omega

lemma extra_switches : (∑ i, extraCount n q h X long i * switches (D.extraTile i)) =
    extraPairs n q X := by
  rw [D.extra_sum switches]
  simp only [switches,Tile.switch,Bool.false_eq_true,if_true,if_false,mul_zero,
    mul_one,sum_const_zero,zero_add,sum_const,smul_eq_mul,card_univ,Cross,Fintype.card_fin]
  exact D.pairs_used

def book : Book n m q h long (Main h) (Supplement n q h X long) where
  main := mainTile h long
  mainQty := mainCount n q h X
  extra := D.extraTile
  extraQty := extraCount n q h X long
  mainFit := D.main_fit
  extraFit := D.extra_fit
  zero := main_zero
  positive := main_positive
  hits t ht := by rw [D.main_hits ht,D.extra_hits ht,D.surplus_plus ht]
  pairs := by rw [D.main_switches,D.extra_switches,D.pair_split,D.pairs_expected]
  total := D.main_total

lemma targets (i : ℕ) : D.book.targets i = mainSize n q h X long i := D.main_sizes i

lemma additions (i : ℕ) :
    D.book.additions i =
      (∑ t ∈ range h, if t+long.toNat=i then singles n q h X long t else 0) +
      ((∑ t ∈ range h, if 2*t+1=i then twins n q h X long t else 0) +
      ∑ a, if D.tip a true + D.tip a false + 1 = i then 1 else 0) := by
  have e := D.extra_sum (fun w => if w.len long = i then 1 else 0)
  have a (t) : (Tile.one t).len long = t+long.toNat := by cases long <;> rfl
  have b (t) : (Tile.swap t t).len long = 2*t+1 := by rw [Tile.len,two_mul]
  simp only [a,b,mul_ite,mul_one,mul_zero] at e
  exact e

theorem additions_support {d : ℕ}
    (hs : ∀ t<h, 0 < singles n q h X long t → t+long.toNat ≤ d)
    (hp : ∀ t<h, 0 < inPairs n q h X long t → 2*t+1 ≤ d)
    (hi : d < i) : D.book.additions i = 0 := by
  rw [D.additions]
  have a (t) (ht : t ∈ range h) :
      (if t+long.toNat=i then singles n q h X long t else 0) = 0 := by
    have := hs t (mem_range.mp ht)
    split <;> omega
  have b (t) (ht : t ∈ range h) :
      (if 2*t+1=i then twins n q h X long t else 0) = 0 := by
    have := hp t (mem_range.mp ht)
    unfold twins
    split <;> omega
  have c (j : Cross n q h X long) (_ : j ∈ univ) :
      (if D.tip j true+D.tip j false+1=i then 1 else 0 : ℕ) = 0 := by
    have := hp _ (D.tip_lt j true) (D.tip_selected j true)
    have := hp _ (D.tip_lt j false) (D.tip_selected j false)
    split <;> omega
  rw [sum_eq_zero a,sum_eq_zero b,sum_eq_zero c,add_zero,add_zero]

end Base

end Furedi.Outer.Design
