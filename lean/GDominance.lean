import GFamily
import TenGale

/-!
# Arbitrary lengths and the exact rank obstruction

For an unordered, indexed list of lengths the majorization inequalities may
be tested on all subsets of indices. This avoids any ordering convention
for repeated lengths. The sorted formulation is recovered below.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi

variable {n m : ℕ} {s : Fin m → ℕ}

def rankLimit (n t : ℕ) := ∑ j ∈ range (n+1), min t (n.choose j)

def Admissible (n : ℕ) {m : ℕ} (s : Fin m → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ (∑ i, s i) = 2^n ∧
  ∀ I : Finset (Fin m), (∑ i ∈ I, s i) ≤ rankLimit n I.card

/-- A purely numerical assignment of ranks to rows. A visit in the
specified rank carries no information about which subset is visited. -/
def VisitTable (n : ℕ) {m : ℕ} (s : Fin m → ℕ) : Prop :=
  ∃ T : Fin m → Finset (Fin (n+1)), (∀ i, (T i).card = s i) ∧
    ∀ j, (univ.filter fun i => j ∈ T i).card = n.choose j.val

theorem column_sum (T : Fin m → Finset (Fin (n+1))) (I : Finset (Fin m)) :
    ∑ j, (I.filter fun i => j ∈ T i).card = ∑ i ∈ I, (T i).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by simp)

theorem VisitTable.admissible (h : VisitTable n s) (pos : ∀ i, 0 < s i) :
    Admissible n s := by
  obtain ⟨T,hT,count⟩ := h
  refine ⟨pos,?_,?_⟩
  · simp_rw [← hT]
    rw [← column_sum]
    simp_rw [count]
    rw [Fin.sum_univ_eq_sum_range n.choose,Nat.sum_range_choose]
  intro I
  simp_rw [← hT]
  rw [← column_sum,rankLimit,sum_range]
  apply sum_le_sum
  intro j _
  apply le_min (card_filter_le _ _)
  rw [← count j]
  exact card_le_card (filter_subset_filter _ (subset_univ I))

theorem Admissible.cut (h : Admissible n s) :
    Slots.Cut s (fun j : Fin (n+1) => n.choose j.val) := by
  intro I T
  refine (h.2.2 I).trans ?_
  rw [rankLimit,sum_range,←sum_add_sum_compl T,compl_eq_univ_sdiff,add_comm]
  apply Nat.add_le_add
  · have h₀ := sum_le_sum (s:=univ \ T)
      (fun j _ => min_le_left I.card (n.choose j.val))
    rw [sum_const,smul_eq_mul,mul_comm] at h₀
    convert h₀ using 5
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem Admissible.table (h : Admissible n s) : VisitTable n s := by
  obtain ⟨v,inj,cap⟩ := Slots.arrange _ _ h.cut
  let T (i : Fin m) := univ.image (v i)
  have size (i : Fin m) : (T i).card = s i := by
    rw [show T i = _ from rfl,card_image_of_injective _ (inj i),card_univ,Fintype.card_fin]
  have le (j : Fin (n+1)) (_ : j ∈ univ) :
      (univ.filter fun i => j ∈ T i).card ≤ n.choose j.val := by
    simpa [T] using cap j
  have total : ∑ j, (univ.filter fun i => j ∈ T i).card =
      ∑ j : Fin (n+1), n.choose j.val := by
    rw [column_sum,Fin.sum_univ_eq_sum_range n.choose,Nat.sum_range_choose]
    simpa only [size] using h.2.1
  exact ⟨T,size,fun j => (sum_eq_sum_iff_of_le le).mp total j (mem_univ _)⟩

theorem admissible_iff_table (pos : ∀ i, 0 < s i) :
    Admissible n s ↔ VisitTable n s :=
  ⟨Admissible.table,fun h => h.admissible pos⟩

theorem Partitions.table (h : Partitions n m s) : VisitTable n s := by
  obtain ⟨f,hf⟩ := h
  let r (i : Fin m) (k : Fin (s i)) : Fin (n+1) :=
    ⟨(f ⟨i,k⟩).card,Nat.lt_succ_of_le (by simpa using card_le_univ (f ⟨i,k⟩))⟩
  have inj (i : Fin m) : Function.Injective (r i) := by
    have a : StrictMono (r i) := fun _ _ h => Finset.card_lt_card (hf i h)
    exact a.injective
  let T (i : Fin m) := univ.image (r i)
  have size (i : Fin m) : (T i).card = s i := by
    unfold T
    rw [card_image_of_injective _ (inj i),card_univ,Fintype.card_fin]
  have v (j : Fin (n+1)) : (univ.filter fun i => j ∈ T i).card ≤ n.choose j.val := by
    have e : ∀ i ∈ (univ.filter fun i => j ∈ T i), ∃ k, r i k = j := by
      intro i hi
      obtain ⟨k,_,hk⟩ := mem_image.mp (mem_filter.mp hi).2
      exact ⟨k,hk⟩
    let S := univ.filter fun i => j ∈ T i
    choose t ht using (fun i : ↥S => e i i.property)
    let g (i : ↥S) := f ⟨i.val,t i⟩
    have sub (i : ↥S) : g i ∈ lev n j.val :=
      in_lev.mpr (congrArg Fin.val (ht i))
    have hi : Function.Injective g :=
      fun a b hab => Subtype.ext (Sigma.mk.inj (f.injective hab)).1
    have c := card_le_card (show univ.image g ⊆ lev n j.val from
      image_subset_iff.mpr fun i _ => sub i)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,lev_card] at c
    exact c
  have total : ∑ j, (univ.filter fun i => j ∈ T i).card =
      ∑ j : Fin (n+1), n.choose j.val := by
    rw [column_sum,Fin.sum_univ_eq_sum_range n.choose,Nat.sum_range_choose]
    have cc := Fintype.card_congr f
    unfold Cube at cc
    rw [Fintype.card_sigma,Fintype.card_finset,Fintype.card_fin] at cc
    simpa only [size,Fintype.card_fin] using cc
  exact ⟨T,size,fun j => (sum_eq_sum_iff_of_le (fun x _ => v x)).mp total j (mem_univ _)⟩

theorem Partitions.necessary (h : Partitions n m s) (pos : ∀ i, 0 < s i) :
    Admissible n s := h.table.admissible pos

end Furedi
