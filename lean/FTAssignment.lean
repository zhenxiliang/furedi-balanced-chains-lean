import FTJumpCheck

/-!
# Matching raw rods to shortened classes with transfers

The raw index type contains two disjoint copies of the moving crews,
one for the donors and one for the receivers. Each ordinary stock
copy gets a separate raw rod. A key-preserving bijection allocates the
actual birth ranks before any endpoint matching is chosen.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}
variable {T : Shifts}

abbrev Crew (T : Shifts) (g : Fin T.length) := Fin (T.get g).count
abbrev Member (T : Shifts) := Σ g : Fin T.length, Crew T g
abbrev Raw (s : Stock) (T : Shifts) := Copy s ⊕ (Member T ⊕ Member T)

def group (i : Member T) := T.get i.1
def giver (s : Stock) (i : Member T) : Raw s T := .inr (.inl i)
def taker (s : Stock) (i : Member T) : Raw s T := .inr (.inr i)

def rawPattern (s : Stock) (T : Shifts) : Raw s T → Pattern :=
  Sum.elim (pattern s) (Sum.elim (fun i => (group i).donor) (fun i => (group i).receiver))

def rawKey (s : Stock) (T : Shifts) (long : Bool) : Raw s T → ℕ :=
  Sum.elim (fun i => (pattern s i).extent long)
    (Sum.elim (fun i => (group i).src long) (fun _ => 1))

lemma sum_members (T : Shifts) (f : Shift → ℕ) :
    ∑ i : Member T, f (group i) = (T.map fun w => w.count * f w).sum := by
  rw [Fintype.sum_sigma]
  simp only [group,Crew,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun w : Shift => w.count * f w) ∘ T.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

lemma sum_raw (s : Stock) (T : Shifts) (f : Pattern → ℕ) :
    (∑ i : Raw s T, f (rawPattern s T i)) = st (s ++ jobs T) f := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rawPattern,Sum.elim_inl,Sum.elim_inr]
  rw [sum_copy,← sum_add_distrib,sum_members T (fun w => f w.donor + f w.receiver)]
  have e : (T.map (fun w => w.count * (f w.donor + f w.receiver))).sum = st (jobs T) f := by
    unfold st jobs
    induction T with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
        Shift.jobs,List.map_nil,List.sum_nil,mul_add,add_zero] at ih ⊢
      rw [ih]
  rw [e]
  simp only [st,List.map_append,List.sum_append]

lemma count_raw (s : Stock) (T : Shifts) (long : Bool) (k : ℕ) :
    (∑ i : Raw s T, if rawKey s T long i = k then 1 else 0) =
      copiesAt s long k + debit T long k := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rawKey,Sum.elim_inl,Sum.elim_inr]
  rw [sum_copy s (fun p => if p.extent long=k then 1 else 0),← sum_add_distrib,
    sum_members T (fun w => (if w.src long=k then 1 else 0) + (if 1=k then 1 else 0))]
  unfold copiesAt debit
  apply congrArg₂ (· + ·)
  · exact st_congr fun x _ => by simp only [eq_comm]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Shift.charge,mul_add,mul_ite,mul_one,mul_zero]

lemma volume_raw (s : Stock) (T : Shifts) (long : Bool) :
    (∑ i : Raw s T, (rawPattern s T i).extent long) = ∑ i : Raw s T, rawKey s T long i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rawKey,rawPattern,Sum.elim_inl,Sum.elim_inr,Shift.receiver_len,Shift.src]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i _
  omega

structure Assignment (n q K : ℕ) (long : Bool) (s : Stock) (T : Shifts) where
  place : Raw s T ≃ Rod n q
  key : ∀ i, retained K long (place i) = rawKey s T long i

namespace Moving
variable (D : Moving n m q h K d long s T)

include D in
lemma member (i : Member T) : (group i).Ok n q h K long := D.shifts _ (T.get_mem i.1)

include D in
lemma assign : Nonempty (Assignment n q K long s T) := by
  have a (i : Raw s T) : 1 ≤ rawKey s T long i ∧ rawKey s T long i ≤ K := by
    have c := D.head.short
    rcases i with i|i|i
    · exact (ok_stock D.stock _ (s.get_mem i.1)).2
    · have e := D.member i
      have h1 := e.pos
      have h2 := e.short
      change 1 ≤ (group i).src long ∧ (group i).src long ≤ K
      rw [Shift.src] at h2 ⊢
      omega
    · exact ⟨le_rfl,by change 1 ≤ K;omega⟩
  have z (i : Rod n q) : 1 ≤ retained K long i ∧ retained K long i ≤ K := by
    have b := retained_range D.head.short long i
    exact ⟨b.1,b.2.1⟩
  have e (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ K) :
      (∑ i : Raw s T, if rawKey s T long i = k then 1 else 0) =
        ∑ i : Rod n q, if retained K long i = k then 1 else 0 := by
    rw [count_raw,D.cols k h1 h2,retained_count D.head.mid D.head.room long h1 h2]
  obtain ⟨f,hf⟩ := align_keys _ _ a z e
  exact ⟨⟨f,hf⟩⟩

end Moving

namespace Assignment
variable (E : Assignment n q K long s T)

def born (i : Raw s T) := birth n q (E.place i)
def row (i : Raw s T) := (rawPattern s T i).extend long (loose K long (E.place i))

lemma stock_inv (hq : q ≤ n/2) : Inventory n q E.born := by
  refine ⟨hq,fun i => birth_le (E.place i),?_⟩
  intro r hr
  unfold Live
  rw [Fintype.card_subtype,card_filter]
  exact (E.place.sum_comp (fun i => if birth n q i ≤ r then 1 else 0)).trans (born_by hq hr)

lemma virtual (z : Header n m q h K d long false) : Nonempty (Virtual E.born q long false d) := by
  have e : Fintype.card (Fin d) ≤ Fintype.card (Live E.born (q-5)) := by
    rw [Fintype.card_fin,(E.stock_inv z.mid).count _ (Nat.sub_le _ _)]
    exact z.space
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨⟨f,by have := z.dim;have := z.low;omega,z.empty⟩⟩

lemma items (D : Moving n m q h K d long s T) (t) (ht : t<h) :
    (∑ i, (E.row i).hits t) + (if t=0 then d else 0) = demand n q t := by
  have e := E.place.sum_comp (fun i => ((filler long (loose K long i)).map (Tile.hits t)).sum)
  rw [total_fillers D.head.mid D.head.short D.head.room] at e
  simp only [row,Pattern.hits,Pattern.parts_extend,List.map_append,List.sum_append,sum_add_distrib]
  change ((∑ i : Raw s T, (rawPattern s T i).hits t) + _) + _ = _
  rw [sum_raw s T (Pattern.hits t),e]
  exact D.items t ht

lemma good (D : Moving n m q h K d long s T) (i : Raw s T) : (E.row i).valid h long false := by
  apply Pattern.extend_valid _ D.head.types
  rcases i with i|i|i
  · exact (ok_stock D.stock _ (s.get_mem i.1)).1
  · exact (D.member i).valid
  exact (D.member i).recipient

lemma volume (D : Moving n m q h K d long s T) :
    (∑ i, (E.row i).extent long) = ∑ i, (q+1-E.born i) := by
  simp only [row,Pattern.extend_len _ _ _ D.head.short D.head.room,sum_add_distrib]
  rw [volume_raw,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← E.key i,loose]
  exact Nat.add_sub_of_le (retained_range D.head.short long _).2.2

lemma local_len (D : Moving n m q h K d long s T) (i : Copy s) :
    (E.row (.inl i)).extent long = q+1-E.born (.inl i) := by
  rw [row,Pattern.extend_len _ _ _ D.head.short D.head.room]
  change rawKey s T long (.inl i) + _ = _
  rw [← E.key,loose]
  exact Nat.add_sub_of_le (retained_range D.head.short long _).2.2

lemma unchanged (i : Raw s T) (hs : rawKey s T long i + 2 ≤ K) :
    E.row i = rawPattern s T i ∧ q+1-E.born i = rawKey s T long i := by
  have e := E.key i
  unfold retained keep at e
  have a : q+1-E.born i = rawKey s T long i := by
    unfold born
    split_ifs at e <;> omega
  have b : loose K long (E.place i) = 0 := by
    rw [loose,E.key]
    exact Nat.sub_eq_zero_of_le a.le
  exact ⟨by cases long <;> simp [row,b,Pattern.extend,filler,ones,twos],a⟩

lemma giver_info (D : Moving n m q h K d long s T) (i : Member T) :
    E.row (giver s i) = (group i).donor ∧
      q+1-E.born (giver s i) = (group i).donor.extent long + (group i).amount :=
  E.unchanged (giver s i) (D.member i).short

lemma taker_info (D : Moving n m q h K d long s T) (i : Member T) :
    E.row (taker s i) = (group i).receiver ∧ q+1-E.born (taker s i) = 1 := by
  have b := (D.member i).short
  have c := (D.member i).head
  have p := (D.member i).pos
  unfold Shift.src at b
  exact E.unchanged (taker s i) (by change 1+2 ≤ K;omega)

end Assignment

end Furedi.Outer.FiniteTable
