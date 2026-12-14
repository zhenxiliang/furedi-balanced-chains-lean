import RWReserve

/-!
# Recover the reserved cycles from uniform blocks

A block is specified by its starting volume, the number of objects,
their common length, and the alignment of its first boundary. There
is no need to identify the p-th crossing in advance. Inverting the
cumulative volume at the block boundaries supplies all the indices.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {a k n c d B q : ℕ} {I R J S : Type}

namespace Line
variable [Fintype I] {len : I → ℕ} {L : Line len}

structure Batch (L : Line len) (a n k : ℕ) : Prop where
  pos : 0 < k
  bound : a + n*k ≤ ∑ i, len i
  aligned : ∀ i, L.Holds i a → L.start i = a
  uniform : ∀ i x, a ≤ x → x < a + n*k → L.Holds i x → len i = k

namespace Batch
variable (D : L.Batch a n k)

include D in
lemma coord_lt (i : Fin n) : a + i.val*k < a + n*k :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right i.isLt D.pos) _

def get (i : Fin n) : I :=
  L.find _ ((D.coord_lt i).trans_le D.bound)

lemma holds (i : Fin n) : L.Holds (D.get i) (a+i.val*k) := L.find_holds _

lemma length (i : Fin n) : len (D.get i) = k :=
  D.uniform _ _ (Nat.le_add_right _ _) (D.coord_lt i) (D.holds i)

lemma start (i : Fin n) : L.start (D.get i) = a+i.val*k := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero =>
    have h := D.holds ⟨0,hi⟩
    simp only [zero_mul,add_zero] at h ⊢
    exact D.aligned _ h
  | succ i ih =>
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt hi⟩
    have he : L.stop (D.get j) = a+(i+1)*k := by
      rw [Line.stop,D.length,show L.start (D.get j) = a+i*k from ih j.isLt,Nat.succ_mul,add_assoc]
    have hp : L.start (D.get j) < L.stop (D.get j) :=
      Nat.lt_add_of_pos_right ((D.length j).symm ▸ D.pos)
    refine Eq.trans (L.next hp ?_) he
    rw [he]
    exact D.holds ⟨_,hi⟩

lemma injective : Function.Injective D.get := by
  intro i j he
  have eq : a+i.val*k = a+j.val*k := by rw [← D.start i,he,D.start]
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right D.pos (Nat.add_left_cancel eq))

/-- Enumerate n copies of r consecutive objects as an embedded grid. -/
def grid {r B : ℕ} (E : L.Batch a (B*r) k) : Fin B × Fin r ↪ I where
  toFun p := E.get ⟨p.1.val*r+p.2.val,by
    have he := Nat.mul_le_mul_right r p.1.isLt
    rw [Nat.succ_mul] at he
    omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have he : i.val*r+j.val = i'.val*r+j'.val := congrArg Fin.val (E.injective h)
    have eq : i = i' := by
      apply Fin.ext
      rcases lt_trichotomy i.val i'.val with hl|hl|hl
      · have t := Nat.mul_le_mul_right r hl
        rw [Nat.succ_mul] at t
        omega
      · exact hl
      have t := Nat.mul_le_mul_right r hl
      rw [Nat.succ_mul] at t
      omega
    subst i'
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))

lemma grid_start {r B : ℕ} (E : L.Batch a (B*r) k) (i : Fin B) (j : Fin r) :
    L.start (E.grid (i,j)) = a + i.val*(r*k) + j.val*k := by
  simp only [grid,Function.Embedding.coeFn_mk,E.start]
  ring

lemma grid_length {r B : ℕ} (E : L.Batch a (B*r) k) (i : Fin B) (j : Fin r) :
    len (E.grid (i,j)) = k := E.length _

lemma grid_holds {r B : ℕ} (E : L.Batch a (B*r) k) (i : Fin B) (j : Fin r) :
    a ≤ L.start (E.grid (i,j)) ∧ L.start (E.grid (i,j)) < a+B*r*k ∧
      L.Holds (E.grid (i,j)) (L.start (E.grid (i,j))) := by
  have h := E.grid_length i j
  refine ⟨by rw [E.grid_start]; omega,?_,le_rfl,Nat.lt_add_of_pos_right (h.symm ▸ E.pos)⟩
  simp only [grid,Function.Embedding.coeFn_mk,E.start]
  have he := Nat.mul_le_mul_right r i.isLt
  rw [Nat.succ_mul] at he
  exact E.coord_lt ⟨i.val*r+j.val,by omega⟩

end Batch
end Line

namespace Sweep
variable {b : R → ℕ} [Fintype J] [Fintype S] {D : Sweep b q J S}

structure Period (D : Sweep b q J S) (a d c B : ℕ) : Prop where
  enough : d ≤ c
  residue : c % d = 1 % d
  stock : D.stock.Batch a (B*d) c
  jobs : D.jobs.Batch a (B*c) d

namespace Period
variable (H : D.Period a d c B)

def cycle : D.Cycle d c B where
  pos := H.jobs.pos
  enough := H.enough
  residue := H.residue
  base i := a + i.val*(d*c)
  supply i r := H.stock.grid (i,r)
  jobs := H.jobs.grid
  strip_len i r := H.stock.grid_length i r
  strip_start i r := H.stock.grid_start i r
  job_len i k := H.jobs.grid_length i k
  job_start i k := by rw [H.jobs.grid_start,Nat.mul_comm c d]

lemma local_heads (hl : ∀ j x, a ≤ x → x < a+B*c*d → D.jobs.Holds j x →
    0 < (D.head j).len) : H.cycle.Local := by
  intro i k
  obtain ⟨hu,hv,hx⟩ := H.jobs.grid_holds i k
  exact hl _ _ hu hv hx

end Period
end Sweep

end
end Furedi.Outer.Rewire
