import UJoint

/-! Turn the ordinary and joint matchings into the directed links used by
the chain construction. The quotient bounds are needed only when the
resulting chains are indexed, so the matching lemma is slightly stronger. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable [Target]

variable {n k : ℕ} {a : ℕ → ℕ → ℕ} {g : ℕ → ℕ}

namespace Cells

lemma routed (B : Cells n k a) (hk : 2 ≤ k) (D : Diagram n k a g) : Nonempty (Routed n k) := by
  have hsize : M n - (B.slot k).card ≤ (B.slot (k-2)).card := by
    rw [B.full D (by omega : k-2 < k-1)]
    exact Nat.sub_le _ _
  obtain ⟨U',hu,hc⟩ := exists_subset_card_eq hsize
  obtain ⟨M⟩ := B.joint hk D U' hu hc
  have hx := B.disjoint (by omega : k-2 ≤ k) (by omega : k-1 ≤ k) (by omega)
  have hp := B.disjoint (by omega : k-1 ≤ k) (le_refl k) (by omega)
  have hd := B.dummy_disjoint hk U' hu
  have pred (y : Cube n) (hy : y ∈ B.slot (k-1) ∪ B.slot k) :
      M.g y ∈ B.slot (k-2) ∪ B.slot (k-1) ∧ M.g y ⊂ y ∧
      (y ∈ B.slot (k-1) → M.g y ∈ B.slot (k-2)) := by
    obtain ⟨h1,h2⟩ := M.backward y (mem_union_left _ hy)
    refine ⟨h1,?_⟩
    rcases h2 with ⟨hz,_,hs⟩|⟨_,hz,hs⟩|⟨_,hz⟩
    · exact ⟨hs,fun _ => hz⟩
    · exact ⟨hs,fun h => (disjoint_left.mp hp h hz).elim⟩
    · exact (disjoint_left.mp hd hy hz).elim
  let L (d : ℕ) (h : d+1 < k-1) := Classical.choice (B.pair D h)
  let f (d : ℕ) := if h : d+1 < k-1 then (L d h).f else id
  refine ⟨{
    cell := B.slot
    unique := fun _ _ hd he => B.unique hd he
    cover := B.complete
    size := fun _ hd => B.full D hd
    link := f
    next := ?_
    inj := ?_
    onto := ?_
    pred := M.g
    low := fun y hy => (pred y (mem_union_left _ hy)).2.2 hy
    high := fun y hy => (pred y (mem_union_right _ hy)).1
    strict := fun y hy => (pred y hy).2.1
    separate := ?_
    pay := ?_
  }⟩
  · intro d h
    dsimp only [f]
    rw [dif_pos h]
    exact (L d h).forward
  · intro d h
    dsimp only [f]
    rw [dif_pos h]
    exact (L d h).inj
  · intro d h y hy
    dsimp only [f]
    rw [dif_pos h]
    exact ⟨(L d h).g y,((L d h).backward y hy).1,(L d h).right y hy⟩
  · intro x h1 y h2 he
    exact M.rev_inj (mem_union_left _ h1) (mem_union_left _ h2) he
  · intro x h1
    have h2 : x ∈ B.slot (k-2) ∪ B.slot (k-1) := mem_union_left _ h1
    refine ⟨M.f x,?_,M.left x h2⟩
    obtain ⟨_,h3⟩ := M.forward x h2
    rcases h3 with ⟨_,hm,_⟩|⟨hm,_,_⟩|⟨hm,_⟩
    · exact hm
    · exact (disjoint_left.mp hx h1 hm).elim
    · exact (disjoint_left.mp hx h1 hm).elim

end Cells

theorem route (hk : 2 ≤ k) (_lo : k*M n ≤ 2^n) (_hi : 2^n < (k+1)*M n)
    (D : Diagram n k a g) (B : Cells n k a) : Nonempty (Routed n k) := by
  exact B.routed hk D

end Furedi
