import RWBlocks
import RWRegimes

/-!
# Rod and supplement classes with arbitrary integer counts

Only the signatures of the classes appear in the arithmetic checks.
The actual rods and slots are indexed by a class and a copy number.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section

variable {R U : Type} {b : R → ℕ} {q h n m : ℕ} {long : Bool}

structure Counts (R U : Type) where
  rods : R → ℕ
  extras : U → ℕ
  present : Nonempty (Items rods)

namespace Counts
variable (N : Counts R U)

abbrev Rod := Items N.rods
abbrev Extra := Items N.extras
abbrev Job := N.Rod ⊕ N.Extra
abbrev Strip := N.Rod × Bool

def birth (b : R → ℕ) (i : N.Rod) := b i.1
def jobQty : R ⊕ U → ℕ := Sum.elim N.rods N.extras
def stripQty (s : R × Bool) := N.rods s.1

def jobIdx : N.Job ≃ Items N.jobQty where
  toFun
    | .inl ⟨i,k⟩ => ⟨.inl i,k⟩
    | .inr ⟨a,k⟩ => ⟨.inr a,k⟩
  invFun
    | ⟨.inl i,k⟩ => .inl ⟨i,k⟩
    | ⟨.inr a,k⟩ => .inr ⟨a,k⟩
  left_inv := by rintro (⟨i,k⟩|⟨a,k⟩) <;> rfl
  right_inv := by rintro ⟨i|a,k⟩ <;> rfl

def stripIdx : N.Strip ≃ Items N.stripQty where
  toFun p := ⟨(p.1.1,p.2),p.1.2⟩
  invFun p := (⟨p.1.1,p.2⟩,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def job (j : N.Job) := (N.jobIdx j).1
def strip (s : N.Strip) := (N.stripIdx s).1

variable (P : Plan b q U long)

def expand : Plan (N.birth b) q N.Extra long where
  tile j := P.tile (N.job j)
  born i := P.born i.1
  zero i := P.zero i.1
  positive i := P.positive i.1
  anchor := Classical.choice N.present
  pin i := P.pin i.1
  fits i := P.fits i.1

lemma head_len (j : N.Job) :
    ((N.expand P).head j).len = (P.head (N.job j)).len := by
  cases j <;> rfl

lemma need (j : N.Job) :
    (N.expand P).need j = P.need (N.job j) := by cases j <;> rfl

lemma strip_len (s : N.Strip) :
    ((N.expand P).strip s).len = (P.strip (N.strip s)).len := by
  rcases s with ⟨i,_|_⟩ <;> rfl

lemma strip_depth (s : N.Strip) :
    ((N.expand P).strip s).depth = (P.strip (N.strip s)).depth := by
  rcases s with ⟨i,_|_⟩ <;> rfl

def jobs : Expansion N.jobQty P.need (N.expand P).need :=
  ⟨N.jobIdx,N.need P⟩

def supplies : Expansion N.stripQty (fun s => (P.strip s).len)
    (fun t => ((N.expand P).strip t).len) :=
  ⟨N.stripIdx,N.strip_len P⟩

variable [Fintype R] [Fintype U]

lemma sum_jobs (f : R ⊕ U → ℕ) :
    ∑ j : N.Job, f (N.job j) = ∑ i, N.jobQty i * f i :=
  (Equiv.sum_comp N.jobIdx (fun t => f t.1)).trans (sum_items _ _)

end Counts

variable [Fintype R] [Fintype U] {P : Plan b q U long} {N : Counts R U}

/-- All counts below are on the class tables before expansion. -/
structure Totals (P : Plan b q U long) (N : Counts R U) (n m h : ℕ) : Prop where
  params : Params n m q h
  inventory : ∀ r≤q, ∑ i, (if b i ≤ r then N.rods i else 0) = n.choose r
  fit : ∀ j, (P.tile j).fits h
  hits : ∀ t<h, ∑ j, N.jobQty j * (P.tile j).hits t = demand n q t
  pairs : (∑ j, N.jobQty j * switches (P.tile j)) + (if long then 2^(n-1) else h*W n) =
    (if long then (h+1)*W n else 2^(n-1))
  space : n.choose (q+1) ≤ n.choose q + n.choose (q-5)

namespace Totals
variable (A : Totals P N n m h)
include A

lemma rods : Inventory n q (N.birth b) := by
  refine ⟨by have := A.params.cut; have := A.params.odd; omega,(N.expand P).born,?_⟩
  intro r hr
  unfold Live
  rw [Fintype.card_subtype,card_filter]
  have e := sum_items N.rods (fun i => if b i ≤ r then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at e
  exact e.trans (A.inventory r hr)

lemma census : Census n q h long (N.expand P).tile := by
  refine ⟨fun j => A.fit _,?_,?_⟩
  · intro t ht
    exact (N.sum_jobs (fun j => (P.tile j).hits t)).trans (A.hits t ht)
  exact (congrArg (· + (if long then 2^(n-1) else h*W n))
    (N.sum_jobs (fun j => switches (P.tile j)))).trans A.pairs

end Totals

end
end Furedi.Outer.Rewire
