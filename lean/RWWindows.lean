import RWPlan
import RWMarks

/-!
# Numerical depth windows before any cuts

For every nonempty intersection of a supply interval and a demand,
either the demand is entirely inside the strip (including a dedicated
short job), or the strip lies in a window common to all jobs of that
length. These inequalities imply both the two-piece property and the
rank separation for arbitrary regrouping.
-/
namespace Furedi.Outer.Rewire.Plan
open Finset FiniteTable
open scoped Classical
noncomputable section

variable {R U : Type} {b : R → ℕ} {q n m h : ℕ} {long : Bool}
    [Fintype R] [Fintype U] {P : Plan b q U long}

structure Windows (P : Plan b q U long) (h : ℕ) where
  jobs : Line P.need
  stock : Line (fun s => (P.strip s).len)
  floor : ℕ
  cap : ℕ → ℕ
  minimum : 6 ≤ floor
  small : ∀ j, P.need j < h
  upper : ∀ j, cap (P.need j) ≤ h+1
  short : ∀ i, 0 < P.need (.inl i) → P.kept i ≤ h ∧ P.kept i + 8 ≤ floor
  deep : ∀ j s x, jobs.Holds j x → stock.Holds s x → floor ≤ (P.strip s).depth
  window : ∀ j s x, jobs.Holds j x → stock.Holds s x →
    (stock.start s ≤ jobs.start j ∧ jobs.stop j ≤ stock.stop s) ∨
    ((P.strip s).depth ≤ cap (P.need j) ∧
      cap (P.need j) + P.need j + 8 ≤ (P.strip s).depth + (P.strip s).len)

namespace Windows
variable (L : P.Windows h)

lemma room (j s x) (hj : L.jobs.Holds j x) (hs : L.stock.Holds s x) :
    P.need j ≤ (P.strip s).len := by
  rcases L.window j s x hj hs with ⟨ha,he⟩|⟨ha,he⟩
  · change L.jobs.start j + P.need j ≤ L.stock.start s + (P.strip s).len at he
    omega
  omega

end Windows

/-- All the data determining the cut positions. The virtual capacity
is checked against the extra type-zero count, without an additional
label-placement hypothesis. -/
structure Input (P : Plan b q U long) (n m h : ℕ) where
  params : Params n m q h
  inventory : Inventory n q b
  census : Census n q h long P.tile
  space : n.choose (q+1) ≤ n.choose q + n.choose (q-5)
  windows : P.Windows h

namespace Input
variable (A : P.Input n m h)

def sweep : Sweep b q (R ⊕ U) (R × Bool) where
  head := P.head
  strip := P.strip
  need := P.need
  jobs := A.windows.jobs
  stock := A.windows.stock
  balance := P.balance A.params A.inventory A.census
  room := A.windows.room

lemma raw_packed : (Cuts.simple A.sweep.raw).Packed := P.packed

lemma packed : A.sweep.cuts.Packed := Sweep.of_raw A.raw_packed

lemma lengths (j) : A.sweep.cuts.len j = (P.tile j).len long :=
  (A.sweep.length j).trans (P.length j)

lemma meet_floor {j s} (hjs : A.sweep.Meets j s) :
    A.windows.floor ≤ (A.sweep.strip s).depth := by
  obtain ⟨x,hx,hy⟩ := hjs
  exact A.windows.deep j s x hx hy

def profile : A.sweep.Profile h where
  depthFloor := A.windows.floor
  cap := A.windows.cap
  small := A.windows.small
  upper j _ := A.windows.upper j
  window j s hj hjs := by
    obtain ⟨x,hx,hy⟩ := hjs
    rcases A.windows.window j s x hx hy with ⟨ha,he⟩|hw
    · exact (Sweep.no_split (D := A.sweep) (j := j) (s := s) ha he
        ((A.sweep.split j).mpr hj)).elim
    exact hw
  short j hj := by
    obtain ⟨hh,hd⟩ := (A.sweep.attach j).mp hj
    cases j with
    | inl i =>
      change 0 + P.kept i ≤ h ∧ 0 + P.kept i + 8 ≤ A.windows.floor
      rw [zero_add]
      exact A.windows.short i hd
    | inr a => exact (Nat.lt_irrefl 0 hh).elim
  deep _ _ _ hjs := A.meet_floor hjs

def palette : Palette A.sweep.cuts h long where
  tile := P.tile
  main := ⟨Sum.inl,fun _ _ e => Sum.inl.inj e⟩
  fit := A.census.fit
  lengths := A.lengths
  zero := P.zero
  starts i := ⟨rfl,rfl,P.kept_pos i⟩
  supplement j hj := by
    cases j with
    | inl i => exact (hj ⟨i,rfl⟩).elim
    | inr a => rfl
  deep j _ hf := by
    change 0 < (A.sweep.front j).len at hf
    rw [Sweep.front_len] at hf
    have hd := hf.trans_le (A.sweep.p_le j)
    have hs := A.meet_floor (A.sweep.begin_meets hd)
    exact (A.windows.minimum.trans hs).trans (Sweep.front_start hd)

end Input
end
end Furedi.Outer.Rewire.Plan
