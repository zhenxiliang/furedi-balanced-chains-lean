import RWBatch

/-!
# Expanding integer multiplicities without enumerating copies

A block of count w and size s occupies w*s units on the volume line.
Its individual objects inherit w consecutive intervals of size s.
All tests about overlapping intervals and uniform batches can therefore
be made on the smaller block tables.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {I J K L : Type} {w size : I → ℕ} {v size' : K → ℕ}
    {len : J → ℕ} {len' : L → ℕ} {a n k x : ℕ} {j : J} {l : L}

abbrev Items (w : I → ℕ) := Σ i, Fin (w i)

lemma sum_items [Fintype I] (w : I → ℕ) (f : I → ℕ) :
    ∑ j : Items w, f j.1 = ∑ i, w i * f i := by
  rw [Fintype.sum_sigma]
  simp

structure Expansion (w size : I → ℕ) (len : J → ℕ) where
  idx : J ≃ Items w
  length : ∀ j, len j = size (idx j).1

namespace Expansion
variable (E : Expansion w size len)

def key (j : J) := (E.idx j).1
def num (j : J) := (E.idx j).2.val

lemma lt (j : J) : E.num j < w (E.key j) := (E.idx j).2.isLt

lemma inj {j j' : J} (h : E.key j = E.key j') (hn : E.num j = E.num j') : j = j' := by
  apply E.idx.injective
  unfold key at h
  unfold num at hn
  generalize E.idx j = t at h hn ⊢
  generalize E.idx j' = t' at h hn ⊢
  rcases t with ⟨i,p⟩
  rcases t' with ⟨i',p'⟩
  change i = i' at h
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hn)

variable [Fintype I] [Fintype J] (V : Line (fun i => w i * size i))

include E in
lemma total : ∑ j, len j = ∑ i, w i * size i := by
  rw [sum_congr rfl (fun j _ => E.length j),Equiv.sum_comp E.idx (fun t => size t.1)]
  exact sum_items w size

def start (j : J) := V.start (E.key j) + E.num j * size (E.key j)

omit [Fintype J] in
lemma end_bound (j : J) :
    E.start V j + len j ≤ V.stop (E.key j) := by
  have h := Nat.mul_le_mul_right (size (E.key j)) (E.lt j)
  rw [Nat.succ_mul] at h
  rw [start,add_assoc,show len j = size (E.key j) from E.length j]
  exact Nat.add_le_add_left h _

omit [Fintype J] in
lemma within {j' : J} (he : E.key j = E.key j') (hn : E.num j < E.num j') :
    E.start V j + len j ≤ E.start V j' := by
  have h := Nat.mul_le_mul_right (size (E.key j')) hn
  rw [Nat.succ_mul] at h
  rw [start,start,show len j = size (E.key j) from E.length j,he,add_assoc]
  exact Nat.add_le_add_left h _

def line : Line len where
  start := E.start V
  bounded j := by
    rw [E.total]
    exact (E.end_bound V j).trans (V.bounded _)
  ordered j j' hj := by
    by_cases he : E.key j = E.key j'
    · rcases lt_or_gt_of_ne (show E.num j ≠ E.num j' from fun h => hj (E.inj he h)) with ha|ha
      · exact Or.inl (E.within V he ha)
      exact Or.inr (E.within V he.symm ha)
    rcases V.ordered _ _ he with h|h
    · exact Or.inl ((E.end_bound V j).trans (h.trans (Nat.le_add_right _ _)))
    exact Or.inr ((E.end_bound V j').trans (h.trans (Nat.le_add_right _ _)))

lemma coarse (h : (E.line V).Holds j x) : V.Holds (E.key j) x :=
  ⟨(Nat.le_add_right _ _).trans h.1,h.2.trans_le (E.end_bound V j)⟩

/-- Equal-sized individual slots in two aligned blocks coincide
whenever they overlap. This is the dedicated-strip case. -/
lemma aligned [Fintype K] [Fintype L] (F : Expansion v size' len')
    (T : Line (fun i => v i * size' i))
    (hj : (E.line V).Holds j x) (hl : (F.line T).Holds l x)
    (ha : V.start (E.key j) ≡ T.start (F.key l) [MOD size (E.key j)])
    (he : size (E.key j) = size' (F.key l)) :
    (E.line V).start j = (F.line T).start l ∧ (E.line V).stop j = (F.line T).stop l := by
  have hu : len j = size (E.key j) := E.length j
  have hv : len' l = size (E.key j) := (F.length l).trans he.symm
  have hm : (E.line V).start j ≡ (F.line T).start l [MOD size (E.key j)] := by
    simp only [Nat.ModEq,line,start,← he,Nat.add_mul_mod_self_right]
    exact ha
  have ho : x - (E.line V).start j ≡ x - (F.line T).start l [MOD size (E.key j)] := by
    apply hm.add_left_cancel
    rw [Nat.add_sub_of_le hj.1,Nat.add_sub_of_le hl.1]
  unfold Line.Holds Line.stop at hj hl
  have hh := ho.eq_of_lt_of_lt (by omega) (by omega)
  unfold Line.stop
  omega

end Expansion

variable [Fintype I] [Fintype J]

/-- A block-level test for an interval consisting of n objects of size k. -/
structure BatchTest (w size : I → ℕ) (V : Line (fun i => w i * size i))
    (a n k : ℕ) : Prop where
  pos : 0 < k
  bound : a + n*k ≤ ∑ i, w i * size i
  aligned : ∀ i, V.Holds i a → V.start i = a
  uniform : ∀ i x, a ≤ x → x < a+n*k → V.Holds i x → size i = k

theorem BatchTest.expand {V : Line (fun i => w i * size i)}
    (H : BatchTest w size V a n k) (E : Expansion w size len) :
    (E.line V).Batch a n k := by
  refine ⟨H.pos,H.bound.trans_eq E.total.symm,?_,?_⟩
  · intro j hj
    have he := H.aligned _ (E.coarse V hj)
    exact le_antisymm hj.1 (he.symm.trans_le (Nat.le_add_right _ _))
  intro j x ha hx hj
  exact (E.length j).trans (H.uniform _ _ ha hx (E.coarse V hj))

end
end Furedi.Outer.Rewire
