import RWRuns

/-!
# Cumulative integer volume

Every object receives an interval on the integer line. A linear order
(e.g. length with any prescribed tie-breaker) supplies these intervals
by prefix sums. Disjointness, the upper bound and the total sum suffice
to invert the layout, even with some zero lengths.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {len : I → ℕ}

structure Line (len : I → ℕ) where
  start : I → ℕ
  bounded : ∀ i, start i + len i ≤ ∑ k, len k
  ordered : ∀ i j, i ≠ j → start i + len i ≤ start j ∨ start j + len j ≤ start i

namespace Line

variable (L : Line len) {i j : I} {x y : ℕ}

def stop (i : I) := L.start i + len i

def Holds (i : I) (x : ℕ) := L.start i ≤ x ∧ x < L.stop i

lemma unique (hi : L.Holds i x) (hj : L.Holds j x) : i = j := by
  by_contra hn
  unfold Holds stop at hi hj
  have := L.ordered i j hn
  omega

/-- A strip containing the first outside position of another strip
starts there. Empty strips at this boundary do not affect the result. -/
lemma next (hi : L.start i < L.stop i) (hj : L.Holds j (L.stop i)) :
    L.start j = L.stop i := by
  have hn : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ hj.2
  have := L.ordered i j hn
  unfold Holds stop at *
  omega

def place (a : Σ i, Fin (len i)) : Fin (∑ i, len i) :=
  ⟨L.start a.1 + a.2.val,lt_of_lt_of_le (Nat.add_lt_add_left a.2.isLt _) (L.bounded _)⟩

lemma bijective : Function.Bijective L.place := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    have he : L.start i + k.val = L.start j + l.val := congrArg Fin.val e
    have hi : L.Holds i (L.start i + k.val) := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left k.isLt _⟩
    have hj : L.Holds j (L.start j + l.val) := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left l.isLt _⟩
    rw [← he] at hj
    obtain rfl := L.unique hi hj
    have hk : k = l := Fin.ext (Nat.add_left_cancel he)
    subst l
    rfl
  simp [Fintype.card_sigma]

lemma covers (hx : x < ∑ i, len i) : ∃ i, L.Holds i x := by
  obtain ⟨⟨i,k⟩,e⟩ := L.bijective.2 ⟨x,hx⟩
  have he : L.start i + k.val = x := congrArg Fin.val e
  rw [← he]
  exact ⟨i,Nat.le_add_right _ _,Nat.add_lt_add_left k.isLt _⟩

def find (x : ℕ) (hx : x < ∑ i, len i) : I := (L.covers hx).choose

lemma find_holds (hx : x < ∑ i, len i) : L.Holds (L.find x hx) x :=
  (L.covers hx).choose_spec

lemma find_eq (hx : x < ∑ i, len i) (hi : L.Holds i x) : L.find x hx = i :=
  L.unique (L.find_holds hx) hi

section Ordered
variable [LinearOrder I] (len : I → ℕ)

/-- Cumulative volume up to but not including i. -/
def before (i : I) : ℕ := ∑ k ∈ univ.filter (· < i), len k

lemma before_bound (i : I) :
    before len i + len i = ∑ k ∈ univ.filter (· ≤ i), len k := by
  have h : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
    ext k
    simp [le_iff_eq_or_lt]
  rw [h,sum_insert (by simp),Nat.add_comm]
  rfl

lemma before_mono (h : i < j) : before len i + len i ≤ before len j := by
  rw [before_bound]
  exact sum_le_sum_of_subset (fun k hk => mem_filter.mpr
    ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hk).2 h⟩)

def sorted : Line len where
  start := before len
  bounded i := by
    rw [before_bound]
    exact sum_le_sum_of_subset (filter_subset _ _)
  ordered i j h := (lt_or_gt_of_ne h).imp (before_mono len) (before_mono len)

end Ordered
end Line
end
end Furedi.Outer.Rewire
