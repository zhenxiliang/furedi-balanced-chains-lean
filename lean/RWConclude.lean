import RWStockPrefix
import RWDirect

/-!
# From the numerical matrix to a balanced minimum partition

All remaining hypotheses refer only to counts, ranks and arithmetic
bounds. The order placements, labels, cycles, cuts, matching tasks and
orientation are derived. No comparison of actual sets occurs in the
input except for the prescribed central matching.
-/
namespace Furedi.Outer.Design.Flow
open Finset FiniteTable Rewire BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {n m q h d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    {j : F.Job} {s : F.Strip}

namespace Data
variable (D : F.Data)

lemma live (hc : D.blocks.span j s) : 0 < F.demand j ∧ 0 < F.size s := by
  have hj := hc.1
  have hs := hc.2.1
  simp only [blocks,Line.stop,job_qty,strip_qty,one_mul,D.need,D.size] at hj hs
  exact ⟨by omega,by omega⟩

lemma ordinary_cross (hc : D.blocks.span j s) (hj : F.jobPhase j = 0)
    (hs : F.stockPhase s = 0) : F.Cross (F.demand j) (F.orig s.1) (F.start s) := by
  have he := Queue.ordinary (Q := D.jobs) (T := D.stock) hc hj hs
  change D.jobs.prior (F.demand j) < D.jobs.upto (F.demand j) ∧
    D.stock.prior (pos (F.orig s.1) (F.start s)) < D.jobs.upto (F.demand j) ∧
    D.jobs.prior (F.demand j) < D.stock.upto (pos (F.orig s.1) (F.start s)) at he
  rw [D.jobs_prior,D.jobs_upto,D.stock_prior,D.stock_upto] at he
  exact he

lemma deep (hc : D.blocks.span j s) : Y.J ≤ (D.plan.strip s).depth := by
  by_cases hs : F.stockPhase s = 0
  · rw [D.start]
    exact D.ordinary_deep hs (D.live hc).2
  exact (D.phase_stock (s := s) (Nat.pos_of_ne_zero hs) rfl).2.symm.le

lemma window (hc : D.blocks.span j s) :
    D.blocks.aligned j s ∨ ((D.plan.strip s).depth ≤ D.check.cap (D.plan.need j) ∧
      D.check.cap (D.plan.need j) + D.plan.need j + 8 ≤
        (D.plan.strip s).depth + (D.plan.strip s).len) := by
  have hd : F.demand j ∈ Y.lengths := mem_Icc.mpr ⟨(D.live hc).1,D.max_demand j⟩
  have he := D.same_phase hc
  by_cases hj : F.jobPhase j = 0
  · right
    have hs := he.symm.trans hj
    obtain ⟨src,endpt⟩ := D.ordinary_strip hs (D.live hc).2
    have hw := D.check.window _ hd _ _ src (D.ordinary_cross hc hj hs)
    rw [D.start,D.size,D.need,endpt]
    exact hw
  have hp := Nat.pos_of_ne_zero hj
  have hm := F.reserved_job hp
  have hd' : F.stockPhase s = F.demand j := he.symm.trans hm.symm
  by_cases hy : Y.periodic n A.additions (F.demand j)
  · right
    obtain ⟨hl,ht⟩ := D.phase_stock (s := s) (D.live hc).1 hd'
    rw [D.need,hl,ht,Reserve.pin,if_pos hy]
    exact D.check.regular _ hd hy
  exact Or.inl (D.rare_aligned (D.live hc).1 hy hm.symm hd')

def limits : Limits D.blocks h where
  floor := Y.J
  cap := D.check.cap
  minimum := D.good.floor
  small j := ((D.need j).trans_le (D.max_demand j)).trans_lt D.good.upper
  upper j := D.check.ceiling _ ((D.need j).trans_le (D.max_demand j))
  short i hi := by
    rw [D.need] at hi
    rw [D.kept]
    have hb := (D.deficit (i := i) hi).1
    have := D.good.small
    exact ⟨by omega,hb⟩
  deep _ _ hc := D.deep hc
  window _ _ hc := D.window hc

include D

theorem central (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8))
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  D.ranges.central D.totals D.limits hn hz π hπ

theorem minimum (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8)) : BalancedMin n :=
  D.ranges.minimum D.totals D.limits hn hz

end Data

namespace Check
variable (H : F.Check)
include H

theorem central (params : Params n m q h) (space : n.choose (q+1) ≤ n.choose q + n.choose (q-5))
    (good : Y.Good q) (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8))
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  (Data.mk params space good H).central hn hz π hπ

theorem minimum (params : Params n m q h) (space : n.choose (q+1) ≤ n.choose q + n.choose (q-5))
    (good : Y.Good q) (hn : 3000 ≤ n) (hz : 44*n ≤ 100*(m-3*h-8)) : BalancedMin n :=
  (Data.mk params space good H).minimum hn hz

end Check
end
end Furedi.Outer.Design.Flow
