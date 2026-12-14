import FTGrid
import FTPattern
import RWFlexible
import OXInside

/-! Reading a pattern on each rod, including the uncut, no-jump case. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire

abbrev Cell (p : R → Pattern) := Σ i : R, (p i).Pos

def firstCells (p : R → Pattern) : R ↪ Cell p where
  toFun i := ⟨i,(p i).head⟩
  inj' _ _ e := (Sigma.mk.inj e).1

lemma first_cell_iff (p : R → Pattern) {i : R} {j : (p i).Pos} :
    (⟨i,j⟩ : Cell p) ∈ Set.range (firstCells p) ↔ j = (p i).head := by
  constructor
  · rintro ⟨a,e⟩
    have hi : a = i := (Sigma.mk.inj e).1
    subst a
    exact (eq_of_heq (Sigma.mk.inj e).2).symm
  rintro rfl
  exact ⟨i,rfl⟩

/-- The conditions common to local rows and rows involved in a transfer. -/
structure Located (b : R → ℕ) (q h : ℕ) (long style : Bool) (p : R → Pattern) where
  run : Cell p → Run b q
  valid : ∀ i, (p i).valid h long style
  top : ∀ i, (run (firstCells p i)).rod = i ∧ (run (firstCells p i)).depth = 0
  positive : ∀ i j, 0 < ((p i).tile j).len long → 0 < (run ⟨i,j⟩).len
  deep : ∀ i (j : (p i).Pos), 0 < (p i).offset long j.val → 0 < (run ⟨i,j⟩).depth
  separate : ∀ j k, (run j).rod = (run k).rod →
    ∀ d, (run j).Contains d → (run k).Contains d → j = k

variable {p : R → Pattern} {d : ℕ}

namespace Located
variable (L : Located b q h long style p)

def grid : Grid b q h style (Cell p) where
  tile j := (p j.1).tile j.2
  run := L.run
  start := firstCells p
  bound j := Pattern.fits_all (L.valid j.1) _
  zero i := (Pattern.first_valid (L.valid i)).2.1
  at_top := L.top
  positive := by
    rintro ⟨i,j⟩ hj
    apply L.positive
    by_cases e : j = (p i).head
    · subst j
      exact (Pattern.first_valid (L.valid i)).2.2.1
        (hj.resolve_left (not_not.mpr (first_cell_iff p |>.mpr rfl)))
    exact (Pattern.later_valid (L.valid i) e).2.1
  separate := L.separate
  mode := by
    rintro ⟨i,j⟩ hj
    dsimp only at hj ⊢
    rw [first_cell_iff] at hj ⊢
    split
    · rename_i hs
      apply L.deep
      apply Pattern.style_offset (h:=h) (hs ▸ L.valid i)
      intro e
      obtain ⟨a,c⟩ := hj.resolve_left (fun k => k.2 e)
      subst j
      exact ((Pattern.first_valid (L.valid i)).2.2.2 hs).2 a c
    rename_i hs
    by_contra ne
    obtain ⟨a,c⟩ := (Pattern.later_valid (L.valid i) ne).2.2 (by simp_all)
    exact hj.elim (fun k => a k.1) (fun k => c k.1 k.2)

variable [Fintype R]

lemma sum_hits (t : ℕ) : ∑ j, (L.grid.tile j).hits t = ∑ i, (p i).hits t := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact Pattern.sum_tile (p i) (Tile.hits t)

theorem tickets (z : Params n m q h) (v : Inventory n q b)
    (V : Virtual b q long style d)
    (hc : ∀ t<h, (∑ i, (p i).hits t) + (if t=0 then d else 0) = demand n q t) :
    let S := L.grid.slots v.born V
    Tickets n m h b S.kind S.primary S.rep := by
  apply L.grid.tickets V z v
  intro t ht
  rw [L.sum_hits,hc t ht]

end Located

/-- A direct cut into contiguous pieces, in order from the top down. -/
def localRows (valid : ∀ i, (p i).valid h long style)
    (len : ∀ i, (p i).extent long = q+1-b i) : Located b q h long style p where
  run j := ⟨j.1,(p j.1).offset long j.2.val,((p j.1).tile j.2).len long,
    ((p j.1).fits long j.2).trans_eq (len j.1)⟩
  valid := valid
  top i := ⟨rfl,Pattern.offset_head (p i) long⟩
  positive _ _ e := e
  deep _ _ e := e
  separate := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e d a c
    change i = k at e
    subst k
    simp only [Run.Contains] at a c
    rcases lt_trichotomy j l with h|rfl|h
    · have := Pattern.step_le long h
      omega
    · rfl
    · have := Pattern.step_le long h
      omega

noncomputable section
variable [Fintype R]

theorem local_flexible (v : ∀ i, b i ≤ q) (V : Virtual b q long style d)
    (valid : ∀ i, (p i).valid h long style) (len : ∀ i, (p i).extent long = q+1-b i)
    (le : Site b q → Site b q → Prop) (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (hrod : ∀ x y, Site.follows x y → le x y) :
    let S := (localRows valid len).grid.slots v V
    AbstractFlexible le S.kind S.rep S.pairs long := by
  let G := (localRows valid len).grid
  let S := G.slots v V
  have volume : ∑ j, (G.runs V j).len = ∑ i, (q+1-b i) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    have z : ∑ i : Fin d, (G.runs V (.inr i)).len = 0 :=
      sum_eq_zero (fun _ _ => rfl)
    rw [z,add_zero]
    apply sum_congr rfl
    intro i _
    exact ((p i).sum_tile (Tile.len long)).trans (len i)
  have packed := Cuts.simple_packed _ (G.separate_all V) volume
  have good : (Cuts.simple (G.runs V)).Valid S.token S.kind S.rep S.pairs long := by
    apply Cuts.simple_valid _ S.token_valid S.token_unique _ (G.same_mark v V)
    rintro (j|i)
    · exact (S.token_len long (.inl j)).symm
    rw [S.token_len]
    change 0 = (Tile.one 0).len long
    rw [(V.zero (Nat.zero_lt_of_lt i.isLt)).1]
    rfl
  exact Cuts.simple_flexible _ packed good le htrans hrod

theorem local_central (z : Params n m q h) (a : Inventory n q b) (V : Virtual b q long style d)
    (valid : ∀ i, (p i).valid h long style) (len : ∀ i, (p i).extent long = q+1-b i)
    (hc : ∀ t<h, (∑ i, (p i).hits t) + (if t=0 then d else 0) = demand n q t)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have T := (localRows valid len).tickets z a V hc
  exact T.no_jump_central (local_flexible a.born V valid len) π hπ

theorem local_balanced (z : Params n m q h) (a : Inventory n q b) (V : Virtual b q long style d)
    (valid : ∀ i, (p i).valid h long style) (len : ∀ i, (p i).extent long = q+1-b i)
    (hc : ∀ t<h, (∑ i, (p i).hits t) + (if t=0 then d else 0) = demand n q t) :
    BalancedMin n := by
  have T := (localRows valid len).tickets z a V hc
  exact T.no_jump (local_flexible a.born V valid len)

end

end Furedi.Outer.FiniteTable
