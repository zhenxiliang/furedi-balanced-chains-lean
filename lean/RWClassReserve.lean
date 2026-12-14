import RWClassWindow

/-!
# Period checks using only start and stop volumes of classes

A row can contain arbitrarily many copies. For the periodic part the
row order within a block is immaterial, as long as its length is the
prescribed common length. The last block of local jobs is allowed to
continue beyond the reserve boundary.
-/
namespace Furedi.Outer.Rewire
open Finset BooleanExtensions
open scoped Classical
noncomputable section

variable {I R U : Type} [Fintype I] [Fintype R] [Fintype U] {b : R → ℕ}
    {n m h q a d c k B : ℕ} {long : Bool}
    {N : Counts R U} {P : Plan b q U long} {F : Blocks P N}

def Overlaps {len : I → ℕ} (V : Line len) (i : I) (a z : ℕ) : Prop :=
  V.start i < V.stop i ∧ V.start i < z ∧ a < V.stop i

lemma overlap_of_holds {len : I → ℕ} {V : Line len} {i : I} {x z : ℕ}
    (hx : a ≤ x) (hz : x < z) (hi : V.Holds i x) : Overlaps V i a z :=
  ⟨hi.1.trans_lt hi.2,hi.1.trans_lt hz,hx.trans_lt hi.2⟩

/-- All tests on a uniform block are finite inequalities on integers. -/
structure Uniform (w size : I → ℕ) (V : Line (fun i => w i * size i))
    (a c k : ℕ) : Prop where
  pos : 0 < k
  count : 0 < c
  bound : a+c*k ≤ ∑ i, w i * size i
  regular : ∀ i, Overlaps V i a (a+c*k) → a ≤ V.start i ∧ size i = k

lemma Uniform.batch {w size : I → ℕ} {V : Line (fun i => w i * size i)}
    (H : Uniform w size V a c k) : BatchTest w size V a c k := by
  refine ⟨H.pos,H.bound,?_,?_⟩
  · intro i hi
    have he := H.regular i (overlap_of_holds le_rfl
      (Nat.lt_add_of_pos_right (Nat.mul_pos H.count H.pos)) hi)
    exact le_antisymm hi.1 he.1
  exact fun i _ hx hz hi => (H.regular i (overlap_of_holds hx hz hi)).2

structure PeriodTest (F : Blocks P N) (a d c B : ℕ) : Prop where
  enough : d ≤ c
  residue : c % d = 1 % d
  stock : Uniform N.stripQty (fun s => (P.strip s).len) F.stock a (B*d) c
  jobs : Uniform N.jobQty P.need F.jobs a (B*c) d

def MainTest (F : Blocks P N) (a d c B : ℕ) : Prop :=
  ∀ j, Overlaps F.jobs j a (a+B*c*d) → 0 < (P.head j).len

def DedicatedTest (F : Blocks P N) (d : ℕ) : Prop :=
  ∀ j s, P.need j = d → F.span j s → F.aligned j s

structure LengthRanges (F : Blocks P N) (B : ℕ) where
  lo : ℕ
  hi : ℕ
  extent : ℕ → ℕ
  short : ∀ j, P.need j ≤ hi
  lower : ∀ i, 0 < P.need (.inl i) → lo ≤ P.need (.inl i)
  regular : ∀ d, 0 < d → lo ≤ d → d ≤ hi →
    ∃ a, PeriodTest F a d (extent d) B ∧ MainTest F a d (extent d) B
  small : ∀ d, 0 < d → d < lo →
    (∃ a, PeriodTest F a d (extent d) B) ∨ DedicatedTest F d

variable (T : Totals P N n m h) (L : Limits F h)

lemma PeriodTest.expand (H : PeriodTest F a d c B) :
    (L.input T).sweep.Period a d c B :=
  ⟨H.enough,H.residue,H.stock.batch.expand (N.supplies P),H.jobs.batch.expand (N.jobs P)⟩

lemma MainTest.expand (H : MainTest F a d c B) :
    (L.input T).sweep.MainBlock a d c B := by
  intro j x hx hz hj
  exact (H _ (overlap_of_holds hx hz ((N.jobs P).coarse F.jobs hj))).trans_eq
    (N.head_len P j).symm

lemma DedicatedTest.expand (hd : 0 < d) (H : DedicatedTest F d) :
    (L.input T).sweep.Dedicated d := by
  let D := (L.input T).sweep
  intro j he
  have hp : 0 < D.need j := hd.trans_eq he.symm
  let s := D.beginBin j hp
  have hj : F.jobLine.Holds j (D.jobs.start j) :=
    ⟨le_rfl,Nat.lt_add_of_pos_right hp⟩
  have hs : F.stripLine.Holds s (D.jobs.start j) := D.begin_holds hp
  have ha := H _ _ ((N.need P j).symm.trans he) (F.span_of_holds hj hs)
  obtain ⟨e₀,e₁⟩ := F.equal_of_aligned hj hs ha
  exact ⟨s,e₀.symm.le,e₁.le⟩

namespace LengthRanges
variable (Y : LengthRanges F B)

def expand : (L.input T).sweep.Regimes B where
  lo := Y.lo
  hi := Y.hi
  extent := Y.extent
  short j := (N.need P j).trans_le (Y.short _)
  lower j hh hp := by
    cases j with
    | inl i => exact Y.lower i.1 hp
    | inr u => exact (Nat.lt_irrefl 0 hh).elim
  regular d hd h₀ h₁ := by
    obtain ⟨a,H,M⟩ := Y.regular d hd h₀ h₁
    exact ⟨a,H.expand T L,M.expand T L⟩
  small d hd h₀ := by
    rcases Y.small d hd h₀ with ⟨a,H⟩|H
    · exact Or.inl ⟨a,H.expand T L⟩
    exact Or.inr (H.expand T L hd)

variable (Y' : LengthRanges F (copies n))

include Y' T L

lemma reserves (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8)) :
    (L.input T).Reserves (copies n) :=
  (L.input T).reserves hn hz (Y'.expand T L)

theorem central (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8))
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  (Y'.reserves T L hn hz).central π hπ

theorem minimum (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8)) : BalancedMin n :=
  (Y'.reserves T L hn hz).minimum

end LengthRanges
end
end Furedi.Outer.Rewire
