import RWClassReserve

/-!
# Sorting the class tables by phases and priorities

Phase zero is the ordinary sweep. Each positive phase is reserved for a
single length. Within the ordinary phase we sort the jobs by length and
the strips by the prescribed order. Ties can be broken arbitrarily.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder K] {len : I → ℕ}
    {a d k x : ℕ} {i j : I}

structure Queue (len : I → ℕ) (K : Type) where
  phase : I → ℕ
  priority : I → K

namespace Queue
variable (Q : Queue len K)

def key (i : I) : Lex (ℕ × Lex (K × Fin (Fintype.card I))) :=
  toLex (Q.phase i, toLex (Q.priority i, Fintype.equivFin I i))

omit [LinearOrder K] in
lemma key_injective : Function.Injective Q.key := by
  intro i j e
  apply (Fintype.equivFin I).injective
  exact congrArg (fun z : Lex (ℕ × Lex (K × Fin (Fintype.card I))) =>
    (ofLex (ofLex z).2).2) e

def before (i : I) : ℕ := ∑ j ∈ univ.filter (fun j => Q.key j < Q.key i), len j

lemma through (i : I) : Q.before i + len i =
    ∑ j ∈ univ.filter (fun j => Q.key j ≤ Q.key i), len j := by
  have he : (univ.filter (fun j => Q.key j ≤ Q.key i)) =
      insert i (univ.filter (fun j => Q.key j < Q.key i)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,le_iff_eq_or_lt,
      Q.key_injective.eq_iff]
  rw [he,sum_insert (by simp),add_comm]
  rfl

lemma step (h : Q.key i < Q.key j) : Q.before i + len i ≤ Q.before j := by
  rw [Q.through]
  exact sum_le_sum_of_subset (fun _ ht =>
    mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp ht).2 h⟩)

def line : Line len where
  start := Q.before
  bounded i := by rw [Q.through]; exact sum_le_sum_of_subset (filter_subset _ _)
  ordered i j h := (lt_or_gt_of_ne (Q.key_injective.ne h)).imp Q.step Q.step

end Queue

namespace Queue
variable (Q : Queue len K)

omit [LinearOrder K] in
def offset (a : ℕ) := ∑ i ∈ univ.filter (fun i => Q.phase i < a), len i

omit [LinearOrder K] in
def mass (a : ℕ) := ∑ i ∈ univ.filter (fun i => Q.phase i = a), len i

omit [LinearOrder K] in
lemma offset_zero : Q.offset 0 = 0 := by simp [offset]

omit [LinearOrder K] in
lemma offset_succ (a : ℕ) : Q.offset (a+1) = Q.offset a + Q.mass a := by
  simp only [offset,mass,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

omit [LinearOrder K] in
lemma offset_mono {a b : ℕ} (hab : a ≤ b) : Q.offset a ≤ Q.offset b :=
  sum_le_sum_of_subset (fun _ hi => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hi).2.trans_le hab⟩)

omit [LinearOrder K] in
lemma offset_le (a : ℕ) : Q.offset a ≤ ∑ i, len i :=
  sum_le_sum_of_subset (filter_subset _ _)

lemma line_start (i : I) : Q.offset (Q.phase i) ≤ Q.line.start i := by
  apply sum_le_sum_of_subset
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,Prod.Lex.toLex_lt_toLex.mpr (Or.inl (mem_filter.mp hj).2)⟩

lemma line_stop (i : I) : Q.line.stop i ≤ Q.offset (Q.phase i + 1) := by
  change Q.before i + len i ≤ _
  rw [Q.through]
  apply sum_le_sum_of_subset
  intro j hj
  have e := (mem_filter.mp hj).2
  simp only [key,Prod.Lex.toLex_le_toLex] at e
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma start_mod (i : I) (a : ℕ) (hi : Q.phase i = a)
    (hd : ∀ j, Q.phase j = a → d ∣ len j) :
    Q.line.start i ≡ Q.offset a [MOD d] := by
  let s := univ.filter (fun j => Q.key j < Q.key i)
  have he : s.filter (fun j => Q.phase j < a) = univ.filter (fun j => Q.phase j < a) := by
    ext j
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun hj => ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hj.trans_eq hi.symm)),hj⟩⟩
  have hm : d ∣ ∑ j ∈ s.filter (fun j => ¬ Q.phase j < a), len j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have e := (mem_filter.mp hj).2
    simp only [key,Prod.Lex.toLex_lt_toLex] at e
    exact hd j (by omega)
  have ht := sum_filter_add_sum_filter_not s (fun j => Q.phase j < a) len
  rw [he] at ht
  change (∑ j ∈ s, len j) ≡ Q.offset a [MOD d]
  rw [← ht]
  exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hm)).trans (by rw [add_zero]; rfl)

lemma at_phase (a : ℕ) (hi : Overlaps Q.line i (Q.offset a) (Q.offset (a+1))) :
    Q.phase i = a := by
  rcases lt_trichotomy (Q.phase i) a with h|h|h
  · exact ((not_le_of_gt hi.2.2) ((Q.line_stop i).trans (Q.offset_mono h))).elim
  · exact h
  exact ((not_le_of_gt hi.2.1) ((Q.offset_mono h).trans (Q.line_start i))).elim

def prior (k : K) := ∑ i ∈ univ.filter (fun i => Q.phase i = 0 ∧ Q.priority i < k), len i

def upto (k : K) := ∑ i ∈ univ.filter (fun i => Q.phase i = 0 ∧ Q.priority i ≤ k), len i

lemma prior_le (hi : Q.phase i = 0) : Q.prior (Q.priority i) ≤ Q.line.start i := by
  apply sum_le_sum_of_subset
  intro j hj
  obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
  apply mem_filter.mpr
  simp only [mem_univ,true_and,key,Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨ha.trans hi.symm,Or.inl hb⟩

lemma le_upto (hi : Q.phase i = 0) : Q.line.stop i ≤ Q.upto (Q.priority i) := by
  change Q.before i + len i ≤ _
  rw [Q.through]
  apply sum_le_sum_of_subset
  intro j hj
  have e := (mem_filter.mp hj).2
  simp only [key,Prod.Lex.toLex_le_toLex,hi,Nat.not_lt_zero,false_or] at e
  exact mem_filter.mpr ⟨mem_univ _,e.1,e.2.elim le_of_lt (fun h => h.1.le)⟩

end Queue
end
end Furedi.Outer.Rewire
