import FTSlots
import RWRuns

/-!
# Local physical slots and virtual requests

For physical slots the run records the initial piece on the same rod
as the representative. The remaining sites of a slot may later come
from a different rod. Virtual fixed zeros are installed injectively on
the live labels of rank q-5.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire

structure Grid (b : R → ℕ) (q h : ℕ) (style : Bool) (J : Type) where
  tile : J → Tile
  run : J → Run b q
  start : R ↪ J
  bound : ∀ j, (tile j).fits h
  zero : ∀ i, (tile (start i)).left = 0
  at_top : ∀ i, (run (start i)).rod = i ∧ (run (start i)).depth = 0
  positive : ∀ j, j ∉ Set.range start ∨ (tile j).paired → 0 < (run j).len
  separate : ∀ j k, (run j).rod = (run k).rod →
    ∀ d, (run j).Contains d → (run k).Contains d → j = k
  mode : ∀ j, ((tile j).left = 0 ∧ j ∉ Set.range start) ∨
      ((tile j).paired ∧ (tile j).right = 0) →
    if style then 0 < (run j).depth else j ∈ Set.range start

structure Virtual (b : R → ℕ) (q : ℕ) (long style : Bool) (d : ℕ) where
  mark : Fin d ↪ Live b (q-5)
  low : 5 ≤ q
  zero : 0 < d → long = false ∧ style = false

noncomputable section

variable {d : ℕ}

def Virtual.site (V : Virtual b q long style d) (i : Fin d) : Site b q :=
  ⟨(V.mark i).val,q-5,(V.mark i).property,Nat.sub_le _ _⟩

lemma Virtual.inj (V : Virtual b q long style d) : Function.Injective V.site := by
  intro i j e
  exact V.mark.injective (Subtype.ext (congrArg Site.rod e))

namespace Grid

variable (G : Grid b q h style J) (v : ∀ i, b i ≤ q) (V : Virtual b q long style d)

def spot (j : J) : Site b q :=
  if e : 0 < (G.run j).len then (G.run j).first e else Site.top v (G.run j).rod

def runs : J ⊕ Fin d → Run b q :=
  Sum.elim G.run (fun i => ⟨(V.mark i).val,0,0,Nat.zero_le _⟩)

def slots : Slots b q (J ⊕ Fin d) where
  tile := Sum.elim G.tile (fun _ => .one 0)
  mark := Sum.elim (G.spot v) V.site
  start := ⟨fun i => .inl (G.start i),fun _ _ e => G.start.injective (Sum.inl.inj e)⟩

lemma spot_first (j) (hj : 0 < (G.run j).len) : G.spot v j = (G.run j).first hj :=
  dif_pos hj

lemma spot_top (i) : G.spot v (G.start i) = Site.top v i := by
  obtain ⟨a,c⟩ := G.at_top i
  unfold spot
  split
  · apply Site.ext
    · exact a
    simp only [Run.first,Run.point_rank,c,Nat.add_zero,Nat.sub_zero,Site.top_rank]
  · rw [a]

lemma fresh_inl (j : J) (t : ℕ) :
    (G.slots v V).Fresh t (.inl j) ↔
      ((G.tile j).left = t ∧ j ∉ Set.range G.start) ∨
      ((G.tile j).paired ∧ (G.tile j).right = t) := by
  simp [Slots.Fresh,slots,Set.mem_range]

lemma fresh_pos {j : J} (hj : (G.slots v V).Fresh t (.inl j)) : 0 < (G.run j).len :=
  G.positive j (((G.fresh_inl v V j t).mp hj).imp And.right And.left)

lemma fresh_virtual {i : Fin d} (hi : (G.slots v V).Fresh t (.inr i)) : t = 0 := by
  simpa [Slots.Fresh,slots,Tile.left,Tile.paired,eq_comm] using hi

lemma spot_ne_virtual {j : J} {i : Fin d} (hj : (G.slots v V).Fresh 0 (.inl j)) :
    G.spot v j ≠ V.site i := by
  have e := G.mode j ((G.fresh_inl v V j 0).mp hj)
  rw [if_neg (by simp [(V.zero (Nat.zero_lt_of_lt i.isLt)).2])] at e
  obtain ⟨r,rfl⟩ := e
  rw [G.spot_top]
  intro eq
  have a : q = q-5 := congrArg Site.rank eq
  have := V.low
  omega

theorem unique : (G.slots v V).Unique := by
  rintro t (j|i) (k|a) hj hk e
  · change G.spot v j = G.spot v k at e
    rw [G.spot_first _ j (G.fresh_pos v V hj),G.spot_first _ k (G.fresh_pos v V hk)] at e
    have t := (G.run j).mem_first (G.fresh_pos v V hj)
    have u := (G.run k).mem_first (G.fresh_pos v V hk)
    rw [e] at t
    obtain ⟨e₁,t⟩ := (G.run j).interval t
    obtain ⟨e₂,u⟩ := (G.run k).interval u
    exact congrArg Sum.inl (G.separate j k (e₁.symm.trans e₂) _ t u)
  · have ht := G.fresh_virtual v V hk
    subst t
    exact (G.spot_ne_virtual v V hj e).elim
  · have ht := G.fresh_virtual v V hj
    subst t
    exact (G.spot_ne_virtual v V hk e.symm).elim
  · exact congrArg Sum.inr (V.inj e)

theorem special : (G.slots v V).Special := by
  by_cases hs : style = true
  · left
    rintro (j|i) hj
    · have e := G.mode j ((G.fresh_inl v V _ _).mp hj)
      rw [if_pos hs] at e
      change (G.spot v j).rank < q
      rw [G.spot_first _ _ (G.fresh_pos v V hj),Run.first,Run.point_rank]
      have := V.low
      dsimp only
      omega
    have := (V.zero (Nat.zero_lt_of_lt i.isLt)).2
    simp [hs] at this
  right
  rintro (j|i) hj
  · have e := G.mode j ((G.fresh_inl v V _ _).mp hj)
    rw [if_neg hs] at e
    obtain ⟨a,rfl⟩ := e
    exact .inl ⟨congrArg Site.rank (G.spot_top v a),a,rfl⟩
  right
  change q-5+5 ≤ q
  have := V.low
  omega

lemma separate_all : ∀ j k, (G.runs V j).rod = (G.runs V k).rod →
    ∀ d, (G.runs V j).Contains d → (G.runs V k).Contains d → j = k := by
  rintro (j|i) (k|a) e d hj hk
  · exact congrArg Sum.inl (G.separate j k e d hj hk)
  · exact (Nat.not_lt_zero d hk.2).elim
  · exact (Nat.not_lt_zero d hj.2).elim
  · exact (Nat.not_lt_zero d hj.2).elim

lemma same_mark (j : J ⊕ Fin d) (a : (G.slots v V).Label)
    (ha : ((G.slots v V).token j).Uses (G.slots v V).pairs a)
    (hj : 0 < (G.runs V j).len) :
    (G.slots v V).rep a = (G.runs V j).first hj := by
  rw [Slots.rep,((G.slots v V).token_uses j a).mp ha]
  cases j with
  | inl j => exact G.spot_first v j hj
  | inr i => exact (Nat.lt_irrefl 0 hj).elim

variable [Fintype J] [Fintype R]

theorem tickets (p : Params n m q h) (a : Inventory n q b)
    (hc : ∀ t<h, (∑ j, (G.tile j).hits t) + (if t=0 then d else 0) = demand n q t) :
    Tickets n m h b (G.slots a.born V).kind (G.slots a.born V).primary (G.slots a.born V).rep := by
  apply (G.slots a.born V).tickets p a _ G.zero (G.spot_top a.born) _ (G.unique a.born V)
    (G.special a.born V)
  · rintro (j|i)
    · exact G.bound j
    exact Tile.fits_iff.mpr ⟨p.depth,p.depth⟩
  · intro t ht
    rw [Fintype.sum_sum_type]
    have e : (∑ i : Fin d, ((Tile.one 0).hits t)) = (if t=0 then d else 0) := by
      by_cases hz : t = 0 <;> simp [Tile.hits,Tile.left,Tile.paired,hz,eq_comm]
    exact (congrArg ((∑ j, (G.tile j).hits t) + ·) e).trans (hc t ht)

end Grid
end

end Furedi.Outer.FiniteTable
