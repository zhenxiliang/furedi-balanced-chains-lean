import RWCensus
import RWTrace

/-!
# Original rods, local heads and remaining supply

Assign a positive main tile to every rod. Keep the smaller of the
original length and this target. If the rod is longer, an optional
dedicated initial strip can be separated from the remainder. This
includes the special strips for rare short supplemental lengths.
The coordinate order of all strips is still free.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section

variable {R U : Type} {b : R → ℕ} {q h n m : ℕ} {long : Bool}

structure Plan (b : R → ℕ) (q : ℕ) (U : Type) (long : Bool) where
  tile : R ⊕ U → Tile
  born : ∀ i, b i ≤ q
  zero : ∀ i, (tile (.inl i)).left = 0
  positive : ∀ i, 0 < (tile (.inl i)).len long
  anchor : R
  pin : R → ℕ
  fits : ∀ i, pin i ≤ (q+1-b i) - (tile (.inl i)).len long

namespace Plan
variable (P : Plan b q U long)

def target (i : R) := (P.tile (.inl i)).len long
def kept (i : R) := min (q+1-b i) (P.target i)
def reserve (i : R) := (q+1-b i) - P.kept i

lemma kept_pos (i : R) : 0 < P.kept i := by
  have := P.born i
  exact lt_min (by omega) (P.positive i)

lemma kept_le (i : R) : P.kept i ≤ q+1-b i := min_le_left _ _

lemma total (i : R) : P.kept i + P.reserve i = q+1-b i :=
  Nat.add_sub_of_le (P.kept_le i)

lemma pin_le (i : R) : P.pin i ≤ P.reserve i :=
  (P.fits i).trans (Nat.sub_le_sub_left (min_le_right _ _) _)

def head : R ⊕ U → Run b q
  | .inl i => ⟨i,0,P.kept i,by rw [zero_add]; exact P.kept_le _⟩
  | .inr _ => ⟨P.anchor,0,0,Nat.zero_le _⟩

/-- The first strip is reserved for a dedicated supplement when pin is
positive. The second is the remaining capacity, possibly zero. -/
def strip : R × Bool → Run b q
  | (i,false) => ⟨i,P.kept i,P.pin i,(Nat.add_le_add_left (P.pin_le i) _).trans_eq (P.total i)⟩
  | (i,true) => ⟨i,P.kept i+P.pin i,P.reserve i-P.pin i,by
      rw [add_assoc,Nat.add_sub_of_le (P.pin_le i),P.total]⟩

def need : R ⊕ U → ℕ
  | .inl i => P.target i - (q+1-b i)
  | .inr a => (P.tile (.inr a)).len long

def raw : (R ⊕ U) ⊕ (R × Bool) → Run b q := Sum.elim P.head P.strip

lemma length (j : R ⊕ U) :
    (P.head j).len + P.need j = (P.tile j).len long := by
  cases j with
  | inl i => simp only [head,need,kept,target]; omega
  | inr a => exact Nat.zero_add _

lemma pieces (i : R) :
    (P.head (.inl i)).len + ((P.strip (i,false)).len + (P.strip (i,true)).len) = q+1-b i := by
  simp only [head,strip,Nat.add_sub_of_le (P.pin_le i),P.total]

lemma separate : ∀ a c, (P.raw a).rod = (P.raw c).rod →
    ∀ d, (P.raw a).Contains d → (P.raw c).Contains d → a = c := by
  rintro ((i|x)|⟨i,_|_⟩) ((j|y)|⟨j,_|_⟩) e d ha hc <;>
    simp only [raw,Sum.elim_inl,Sum.elim_inr,head,strip,Run.Contains,zero_add,
      Nat.not_lt_zero,and_false] at e ha hc
  all_goals
    subst j
    first | rfl | omega

variable [Fintype R] [Fintype U]

lemma capacity :
    (∑ j, (P.head j).len) + (∑ s, (P.strip s).len) = ∑ i, (q+1-b i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hzero : (∑ a : U, (P.head (.inr a)).len) = 0 := sum_eq_zero (fun _ _ => rfl)
  rw [hzero,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,add_comm (P.strip (i,true)).len]
  exact P.pieces i

lemma packed : (Cuts.simple P.raw).Packed := by
  apply Cuts.simple_packed _ P.separate
  rw [Fintype.sum_sum_type]
  exact P.capacity

lemma balance (p : Params n m q h) (I : Inventory n q b)
    (A : Census n q h long P.tile) : ∑ j, P.need j = ∑ s, (P.strip s).len := by
  have he := A.volume p I
  rw [← sum_congr (s₁ := univ) rfl (fun j _ => P.length j),sum_add_distrib] at he
  exact Nat.add_left_cancel (he.trans P.capacity.symm)

end Plan
end
end Furedi.Outer.Rewire
