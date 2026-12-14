import RWJump
import FTSlots

/-!
# Representatives of the large-dimension templates

Every rod supplies one main slot. Other occupied slots start at depth
at least six. Empty slots use distinct virtual sites at depth five.
These rules imply the multiplicity and exceptional-rank hypotheses,
including the extra zero of a (0,0) switch.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section

variable {R J : Type} {b : R → ℕ} {n m q h : ℕ} {C : Cuts b q J} {long : Bool}
    {j k : J}

namespace Cuts

lemma first_part (hj : 0 < C.len j) :
    ∃ u, C.first j hj ∈ (C.run j u).word := by
  rw [first]
  split
  next hh => exact ⟨.head,(C.head j).mem_first hh⟩
  next => exact ⟨.front,(C.front j).mem_first _⟩

lemma Packed.first_unique [Fintype J] [Fintype R] (H : C.Packed)
    (hj : 0 < C.len j) (hk : 0 < C.len k) (he : C.first j hj = C.first k hk) : j = k := by
  obtain ⟨u,hu⟩ := first_part hj
  obtain ⟨v,hv⟩ := first_part hk
  rw [he] at hu
  exact (H.common hu hv).1

end Cuts

/-- A high-dimension numerical label allocation. Virtual requests
are included as ordinary slots of length zero. -/
structure Palette (C : Cuts b q J) (h : ℕ) (long : Bool) where
  tile : J → Tile
  main : R ↪ J
  fit : ∀ j, (tile j).fits h
  lengths : ∀ j, C.len j = (tile j).len long
  zero : ∀ i, (tile (main i)).left = 0
  starts : ∀ i, (C.head (main i)).rod = i ∧ (C.head (main i)).depth = 0 ∧
    0 < (C.head (main i)).len
  supplement : ∀ j, j ∉ Set.range main → (C.head j).len = 0
  deep : ∀ j, j ∉ Set.range main → 0 < (C.front j).len → 6 ≤ (C.front j).depth

abbrev Hollow (C : Cuts b q J) := {j // C.len j = 0}

namespace Palette
variable (A : Palette C h long) (virt : Hollow C ↪ Live b (q-5))

def phantom (j : Hollow C) : Site b q :=
  ⟨(virt j).val,q-5,(virt j).property,Nat.sub_le _ _⟩

def mark (j : J) : Site b q :=
  if hz : C.len j = 0 then phantom virt ⟨j,hz⟩
  else C.first j (Nat.pos_of_ne_zero hz)

def slots : Slots b q J := ⟨A.tile,mark virt,A.main⟩

lemma mark_first (hj : 0 < C.len j) : mark virt j = C.first j hj :=
  dif_neg (Nat.ne_of_gt hj)

lemma top (born : ∀ i, b i ≤ q) (i : R) :
    (A.slots virt).mark (A.main i) = Site.top born i := by
  obtain ⟨hr,hd,hp⟩ := A.starts i
  have hj : 0 < C.len (A.main i) := hp.trans_le (Nat.le_add_right _ _)
  change mark virt _ = _
  rw [mark_first virt hj,Cuts.first,dif_pos hp]
  apply Site.ext
  · exact hr
  simp only [Run.first,Run.point_rank,hd,Nat.add_zero,Nat.sub_zero,Site.top_rank]

include A in
lemma rank_alt (hj : 0 < C.len j) :
    (mark virt j).rank = q ∧ j ∈ Set.range A.main ∨ (mark virt j).rank + 6 ≤ q := by
  rw [mark_first virt hj,Cuts.first]
  by_cases hm : j ∈ Set.range A.main
  · obtain ⟨i,rfl⟩ := hm
    obtain ⟨_,hd,hp⟩ := A.starts i
    rw [dif_pos hp]
    exact Or.inl ⟨by simp [Run.first,hd],i,rfl⟩
  have hz := A.supplement _ hm
  have hp : 0 < (C.front j).len := by
    apply Cuts.front_pos
    unfold Cuts.len at hj
    omega
  rw [dif_neg (by omega)]
  right
  have := Run.first_rank _ hp
  have := A.deep _ hm hp
  omega

include A in
lemma mark_ne_phantom (hq : 5 ≤ q) (hj : 0 < C.len j) (k : Hollow C) :
    mark virt j ≠ phantom virt k := by
  intro e
  have he : (mark virt j).rank = q-5 := congrArg Site.rank e
  have := A.rank_alt virt hj
  omega

lemma injective [Fintype J] [Fintype R] (packed : C.Packed) (hq : 5 ≤ q) :
    Function.Injective (A.slots virt).mark := by
  intro j k e
  change mark virt j = mark virt k at e
  by_cases hj : C.len j = 0
  · rw [show mark virt j = phantom virt ⟨j,hj⟩ from dif_pos hj] at e
    by_cases hk : C.len k = 0
    · rw [show mark virt k = phantom virt ⟨k,hk⟩ from dif_pos hk] at e
      have h : virt ⟨j,hj⟩ = virt ⟨k,hk⟩ := Subtype.ext (congrArg Site.rod e)
      exact congrArg Subtype.val (virt.injective h)
    exact (A.mark_ne_phantom virt hq (Nat.pos_of_ne_zero hk) ⟨j,hj⟩ e.symm).elim
  by_cases hk : C.len k = 0
  · rw [show mark virt k = phantom virt ⟨k,hk⟩ from dif_pos hk] at e
    exact (A.mark_ne_phantom virt hq (Nat.pos_of_ne_zero hj) ⟨k,hk⟩ e).elim
  rw [mark_first virt (Nat.pos_of_ne_zero hj),mark_first virt (Nat.pos_of_ne_zero hk)] at e
  exact packed.first_unique _ _ e

lemma special (hq : 5 ≤ q) : (A.slots virt).Special := by
  right
  intro j _
  change (mark virt j).rank = q ∧ j ∈ Set.range A.main ∨ (mark virt j).rank + 5 ≤ q
  by_cases hj : C.len j = 0
  · rw [show mark virt j = phantom virt ⟨j,hj⟩ from dif_pos hj]
    exact Or.inr (Nat.sub_add_cancel hq).le
  exact (A.rank_alt virt (Nat.pos_of_ne_zero hj)).imp_right (by omega)

lemma valid : C.Valid (A.slots virt).token (A.slots virt).kind
    (A.slots virt).rep (A.slots virt).pairs long := by
  refine ⟨(A.slots virt).token_valid,(A.slots virt).token_unique,?_,?_⟩
  · intro j
    rw [Slots.token_len]
    exact A.lengths j
  intro j a ha hj
  rw [Slots.rep,((A.slots virt).token_uses j a).mp ha]
  exact mark_first virt hj

variable [Fintype J] [Fintype R]

lemma tickets (p : Params n m q h) (inv : Inventory n q b) (packed : C.Packed)
    (counts : ∀ t<h, ∑ j, (A.tile j).hits t = FiniteTable.demand n q t) :
    Tickets n m h b (A.slots virt).kind (A.slots virt).primary (A.slots virt).rep := by
  have hq : 5 ≤ q := by have := p.low; have := p.dim; omega
  exact (A.slots virt).tickets p inv A.fit A.zero (A.top virt inv.born) counts
    (fun _ _ _ _ _ e => A.injective virt packed hq e) (A.special virt hq)

lemma virtual_space (inv : Inventory n q b)
    (room : Fintype.card (Hollow C) ≤ n.choose (q-5)) :
    Nonempty (Hollow C ↪ Live b (q-5)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [inv.count _ (Nat.sub_le _ _)]
  exact room

end Palette
end
end Furedi.Outer.Rewire
