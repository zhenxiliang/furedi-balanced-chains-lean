import RWClass

/-!
# Testing windows on class intervals

Use cross-extrema only for classes whose volume intervals overlap.
Individual members of distinct classes need not be inspected.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section

variable {R U : Type} [Fintype R] [Fintype U] {b : R → ℕ} {n m h q : ℕ} {long : Bool}
    {N : Counts R U} {P : Plan b q U long}

def Touch {I K : Type} [Fintype I] [Fintype K] {len : I → ℕ} {len' : K → ℕ}
    (V : Line len) (T : Line len') (i : I) (k : K) : Prop :=
  V.start i < V.stop i ∧ T.start k < T.stop k ∧
    V.start i < T.stop k ∧ T.start k < V.stop i

lemma touch_of_holds {I K : Type} [Fintype I] [Fintype K] {len : I → ℕ} {len' : K → ℕ}
    {V : Line len} {T : Line len'} {i : I} {k : K} {x : ℕ}
    (hi : V.Holds i x) (hk : T.Holds k x) : Touch V T i k :=
  ⟨hi.1.trans_lt hi.2,hk.1.trans_lt hk.2,hi.1.trans_lt hk.2,hk.1.trans_lt hi.2⟩

structure Blocks (P : Plan b q U long) (N : Counts R U) where
  jobs : Line (fun j => N.jobQty j * P.need j)
  stock : Line (fun s => N.stripQty s * (P.strip s).len)

namespace Blocks
variable (F : Blocks P N)

def aligned (j : R ⊕ U) (s : R × Bool) : Prop :=
  F.jobs.start j ≡ F.stock.start s [MOD P.need j] ∧ P.need j = (P.strip s).len

def span (j : R ⊕ U) (s : R × Bool) : Prop := Touch F.jobs F.stock j s

def jobLine : Line (N.expand P).need := (N.jobs P).line F.jobs

def stripLine : Line (fun s => ((N.expand P).strip s).len) := (N.supplies P).line F.stock

lemma span_of_holds {j : N.Job} {s : N.Strip} {x : ℕ}
    (hj : F.jobLine.Holds j x) (hs : F.stripLine.Holds s x) :
    F.span (N.job j) (N.strip s) :=
  touch_of_holds ((N.jobs P).coarse F.jobs hj) ((N.supplies P).coarse F.stock hs)

lemma equal_of_aligned {j : N.Job} {s : N.Strip} {x : ℕ}
    (hj : F.jobLine.Holds j x) (hs : F.stripLine.Holds s x)
    (ha : F.aligned (N.job j) (N.strip s)) :
    F.jobLine.start j = F.stripLine.start s ∧ F.jobLine.stop j = F.stripLine.stop s :=
  (N.jobs P).aligned F.jobs (N.supplies P) F.stock hj hs ha.1 ha.2

end Blocks
variable {F : Blocks P N}

structure Limits (F : Blocks P N) (h : ℕ) where
  floor : ℕ
  cap : ℕ → ℕ
  minimum : 6 ≤ floor
  small : ∀ j, P.need j < h
  upper : ∀ j, cap (P.need j) ≤ h+1
  short : ∀ i, 0 < P.need (.inl i) → P.kept i ≤ h ∧ P.kept i + 8 ≤ floor
  deep : ∀ j s, F.span j s → floor ≤ (P.strip s).depth
  window : ∀ j s, F.span j s → F.aligned j s ∨
    ((P.strip s).depth ≤ cap (P.need j) ∧
     cap (P.need j) + P.need j + 8 ≤ (P.strip s).depth + (P.strip s).len)

namespace Limits
variable (L : Limits F h)

def windows : (N.expand P).Windows h where
  jobs := F.jobLine
  stock := F.stripLine
  floor := L.floor
  cap := L.cap
  minimum := L.minimum
  small j := (N.need P j).trans_lt (L.small _)
  upper j := by rw [N.need]; exact L.upper _
  short i := L.short i.1
  deep j s _ hj hs := (L.deep _ _ (F.span_of_holds hj hs)).trans_eq (N.strip_depth P s).symm
  window j s _ hj hs := by
    rcases L.window _ _ (F.span_of_holds hj hs) with ha|hw
    · obtain ⟨e₀,e₁⟩ := F.equal_of_aligned hj hs ha
      exact Or.inl ⟨e₀.symm.le,e₁.le⟩
    right
    rw [N.strip_depth,N.need,N.strip_len]
    exact hw

def input (T : Totals P N n m h) : (N.expand P).Input n m h :=
  ⟨T.params,T.rods,T.census,T.space,L.windows⟩

end Limits
end
end Furedi.Outer.Rewire
