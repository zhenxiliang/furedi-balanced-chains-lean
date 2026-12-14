import RWBatch
import RWCopies
import RWAssembly

/-! A single interval of possible main deficits, with the two options
for each smaller supplemental length. A dedicated strip can never
generate a new split group. -/
namespace Furedi.Outer.Rewire
open Finset BooleanExtensions
open scoped Classical
noncomputable section

variable {R U J S : Type} {b : R → ℕ} {q n m h B a d c : ℕ} {long : Bool}

namespace Sweep
variable [Fintype J] [Fintype S] {D : Sweep b q J S}

def MainBlock (D : Sweep b q J S) (a d c B : ℕ) : Prop :=
  ∀ j x, a ≤ x → x < a+B*c*d → D.jobs.Holds j x → 0 < (D.head j).len

def Dedicated (D : Sweep b q J S) (d : ℕ) : Prop :=
  ∀ j, D.need j = d → ∃ s, D.stock.start s ≤ D.jobs.start j ∧ D.jobs.stop j ≤ D.stock.stop s

structure Regimes (D : Sweep b q J S) (B : ℕ) where
  lo : ℕ
  hi : ℕ
  extent : ℕ → ℕ
  short : ∀ j, D.need j ≤ hi
  lower : ∀ j, 0 < (D.head j).len → 0 < D.need j → lo ≤ D.need j
  regular : ∀ d, 0 < d → lo ≤ d → d ≤ hi →
    ∃ a, D.Period a d (extent d) B ∧ D.MainBlock a d (extent d) B
  small : ∀ d, 0 < d → d < lo →
    (∃ a, D.Period a d (extent d) B) ∨ D.Dedicated d

namespace Regimes
variable (E : D.Regimes B)
include E

lemma split_reserve : D.SplitReserve B := by
  intro j hj
  have hp := D.need_pos ((D.split j).mp hj)
  by_cases hx : E.lo ≤ D.need j
  · obtain ⟨a,H,_⟩ := E.regular _ hp hx (E.short j)
    exact ⟨_,⟨H.cycle⟩⟩
  rcases E.small _ hp (lt_of_not_ge hx) with ⟨a,H⟩|h
  · exact ⟨_,⟨H.cycle⟩⟩
  obtain ⟨s,hs,ht⟩ := h j rfl
  exact (no_split hs ht hj).elim

lemma tail_reserve : D.TailReserve B := by
  intro j hj
  obtain ⟨hh,hp⟩ := (D.attach j).mp hj
  obtain ⟨a,H,hl⟩ := E.regular _ hp (E.lower j hh hp) (E.short j)
  exact ⟨_,H.cycle,H.local_heads hl⟩

end Regimes
end Sweep

namespace Plan.Input
variable [Fintype R] [Fintype U] {P : Plan b q U long} (A : P.Input n m h)

lemma reserves (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8))
    (E : A.sweep.Regimes (copies n)) : A.Reserves (copies n) :=
  ⟨hn,hz,copies_enough (by omega),E.split_reserve,E.tail_reserve⟩

end Plan.Input
end
end Furedi.Outer.Rewire
