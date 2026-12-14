import RWSweep
import RWBins

/-!
# Periodic reserves on the volume line

A cycle consists of d strips of length c, read as c demands of length d.
At the p-th internal boundary, the first part of the interrupted demand
has length p because c is congruent to 1 modulo d. B disjoint copies
therefore supply B examples of every possible nontrivial split.
-/
namespace Furedi.Outer.Rewire.Sweep
open Finset
open scoped Classical
noncomputable section

variable {R J S : Type} {b : R → ℕ} {q B d c p : ℕ} [Fintype J] [Fintype S]
    {D : Sweep b q J S} {j : J}

/-- The base coordinate can vary freely between copies. Neither the
total number of other jobs nor their types enter the reserve proof. -/
structure Cycle (D : Sweep b q J S) (d c B : ℕ) where
  pos : 0 < d
  enough : d ≤ c
  residue : c % d = 1 % d
  base : Fin B → ℕ
  supply : Fin B → Fin d → S
  jobs : Fin B × Fin c ↪ J
  strip_len : ∀ i r, (D.strip (supply i r)).len = c
  strip_start : ∀ i r, D.stock.start (supply i r) = base i + r.val * c
  job_len : ∀ i k, D.need (jobs (i,k)) = d
  job_start : ∀ i k, D.jobs.start (jobs (i,k)) = base i + k.val * d

namespace Cycle
variable (Y : Cycle D d c B)

def row (k : Fin c) : Fin B ↪ J :=
  ⟨fun i => Y.jobs (i,k),fun _ _ e => congrArg Prod.fst (Y.jobs.injective e)⟩

include Y in
lemma column (hd : p < d) :
    ∃ k : Fin c, k.val * d + p = p * c := by
  have hr : p*c % d = p := by
    rw [Nat.mul_mod,Y.residue,← Nat.mul_mod,Nat.mul_one,Nat.mod_eq_of_lt hd]
  have he : (p*c/d)*d + p = p*c := by
    rw [Nat.mul_comm _ d,Nat.add_comm]
    simpa only [hr] using Nat.mod_add_div (p*c) d
  have hk : p*c/d < c := by
    apply (Nat.div_lt_iff_lt_mul Y.pos).mpr
    rw [Nat.mul_comm c]
    exact Nat.mul_lt_mul_of_pos_right hd (Y.pos.trans_le Y.enough)
  exact ⟨⟨_,hk⟩,he⟩

lemma front_at (hp : 0 < p) (hd : p < d)
    (k : Fin c) (he : k.val * d + p = p*c) (i : Fin B) :
    D.p (Y.row k i) = p := by
  let j := Y.jobs (i,k)
  let r : Fin d := ⟨p-1,by omega⟩
  let s := Y.supply i r
  have hl : D.need j = d := Y.job_len _ _
  have hx : D.jobs.start j = Y.base i + k.val * d := Y.job_start _ _
  have hs : D.stock.start s = Y.base i + (p-1)*c := Y.strip_start _ _
  have hc : (D.strip s).len = c := Y.strip_len _ _
  have hb : D.stock.stop s = D.jobs.start j + p := by
    change D.stock.start s + (D.strip s).len = _
    have hf : (p-1)*c + c = p*c := by rw [← Nat.succ_mul,show (p-1).succ = p by omega]
    omega
  have hh : D.stock.Holds s (D.jobs.start j) := by
    have hh : D.stock.stop s = D.stock.start s + c := congrArg (D.stock.start s + ·) hc
    have := Y.enough
    exact ⟨by omega,by omega⟩
  have h : 0 < D.need j := hl.symm ▸ Y.pos
  have hb' : D.beginBin j h = s := D.stock.unique (D.begin_holds h) hh
  change D.p j = p
  rw [D.p_eq h,hb',hb,hl]
  omega

include Y in
/-- The full indexed group can contain more examples, or different
kinds of labels, without affecting this lower bound. -/
lemma split_rows (hp : 0 < p) (hd : p < d) :
    ∃ f : Fin B ↪ J, ∀ i, D.p (f i) = p ∧ D.rest (f i) = d - p := by
  obtain ⟨k,hk⟩ := Y.column hd
  refine ⟨Y.row k,fun i => ⟨Y.front_at hp hd k hk i,?_⟩⟩
  rw [rest,Y.front_at hp hd k hk i]
  exact congrArg (· - p) (Y.job_len i k)

def Local : Prop := ∀ i k, 0 < (D.head (Y.jobs (i,k))).len

lemma local_rows (hl : Y.Local) :
    ∃ f : Fin B ↪ J, ∀ i, D.cuts.attach (f i) ∧ D.need (f i) = d := by
  let k : Fin c := ⟨0,Y.pos.trans_le Y.enough⟩
  refine ⟨Y.row k,fun i => ⟨(D.attach _).mpr ⟨hl i k,?_⟩,Y.job_len i k⟩⟩
  change 0 < D.need (Y.jobs (i,k))
  rw [Y.job_len]
  exact Y.pos

end Cycle

/-- One dedicated strip absorbs the entire job, even if its capacity
exceeds the job length. It introduces no new split key. -/
lemma no_split {s : S} (hs : D.stock.start s ≤ D.jobs.start j)
    (he : D.jobs.stop j ≤ D.stock.stop s) : ¬D.cuts.split j := by
  rw [D.split]
  intro hr
  have hp := D.need_pos hr
  have h : D.stock.Holds s (D.jobs.start j) :=
    ⟨hs,lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) he⟩
  have eq := D.stock.unique (D.begin_holds hp) h
  have hm := D.seam hr
  rw [eq] at hm
  have := D.more hr
  omega

/-- The numerical allocation must supply cycles only for lengths that
actually produce a seam. Dedicated small demands need no cycle. -/
def SplitReserve (D : Sweep b q J S) (B : ℕ) : Prop :=
  ∀ j, D.cuts.split j → ∃ c, Nonempty (Cycle D (D.need j) c B)

def TailReserve (D : Sweep b q J S) (B : ℕ) : Prop :=
  ∀ j, D.cuts.attach j → ∃ c, ∃ Y : Cycle D (D.need j) c B, Y.Local

lemma SplitReserve.copies (H : D.SplitReserve B) :
    Groups.Copies D.cuts.split D.cuts.splitKey B := by
  intro j hj
  obtain ⟨c,⟨Y⟩⟩ := H j hj
  have hp := (D.split j).mp hj
  have h := D.add_rest j
  obtain ⟨f,hf⟩ := Y.split_rows (D.p_pos (D.need_pos hp)) (by omega)
  refine ⟨f,?_⟩
  intro i
  obtain ⟨he,hb⟩ := hf i
  rw [D.split]
  simp only [Cuts.splitKey,cuts,front_len,back_len,Prod.mk.injEq]
  omega

lemma TailReserve.copies (H : D.TailReserve B) :
    Groups.Copies D.cuts.attach D.cuts.attachKey B := by
  intro j hj
  obtain ⟨c,Y,hl⟩ := H j hj
  obtain ⟨f,hf⟩ := Y.local_rows hl
  refine ⟨f,fun i => ⟨(hf i).1,?_⟩⟩
  simp only [Cuts.attachKey,D.demand,(hf i).2]

end
end Furedi.Outer.Rewire.Sweep
