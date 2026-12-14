import INBand
import INHalf

/-! Central assembly for prescribed middle matchings. Two independently
constructed half-bands may be used, or the same one on both sides. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
variable {B κ : Type*} {Q : Pairs κ B}
    {σ : B → ℕ} {rep' : B → Cube n}
set_option maxHeartbeats 900000

def opposite (hn : n=2*m+1) : ↥(lev n (m+1)) ≃ ↥(lev n m) where
  toFun z := ⟨z.valᶜ,by rw [in_lev,card_complement,in_lev.mp z.property];omega⟩
  invFun z := ⟨z.valᶜ,by rw [in_lev,card_complement,in_lev.mp z.property];omega⟩
  left_inv _ := Subtype.ext (compl_compl _)
  right_inv _ := Subtype.ext (compl_compl _)

lemma Band.below_middle (hn : n=2*m+1) (L : Band q h m τ rep) : q < m := by
  have nz : (lev n m).Nonempty := by
    rw [← card_pos,lev_card]
    exact Nat.choose_pos (by omega)
  obtain ⟨z,hz⟩ := nz
  let a := L.ending.symm ⟨z,hz⟩
  have e := (L.part.inside _ _ (L.ending_mem a)).1
  rwa [in_lev.mp (L.ending a).property] at e

private lemma match_lengths (L : Band q h m τ rep) (R : Band q h m σ rep')
    (ht : ∀ a, τ a < h) (hs : ∀ b, σ b < h)
    {H : ι → A} {K : κ → B} (hH : P.Selects H) (hK : Q.Selects K)
    (C : Pieces q τ rep P long (P.flags long H))
    (D : Pieces q σ rep' Q long (Q.flags long K))
    (f : A ≃ ↥(lev n m)) (g : B ≃ ↥(lev n m))
    (avoid : ∀ i j, f (H i) ≠ g (K j)) (z : ↥(lev n m)) :
    let base := 2*h + (if long then 1 else 0)
    let len := (L.half C (f.symm z)).card + (R.half D (g.symm z)).card
    base ≤ len ∧ len ≤ base+1 := by
  dsimp only
  rcases L.half_shape ht hH C (f.symm z) with a|⟨a,i,hi⟩ <;>
    rcases R.half_shape hs hK D (g.symm z) with b|⟨b,j,hj⟩
  · split_ifs at * <;> omega
  · split_ifs at * <;> omega
  · split_ifs at * <;> omega
  exact (avoid i j (by rw [hi,hj,Equiv.apply_symm_apply,Equiv.apply_symm_apply])).elim

theorem assemble_two (hn : n=2*m+1) (ht : ∀ a, τ a < h) (hs : ∀ b, σ b < h)
    (L : Band q h m τ rep) (R : Band q h m σ rep')
    (F : Flexible q τ rep P long) (G : Flexible q σ rep' Q long)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (CentralPartition π) := by
  let f := L.ending
  let mate := π.trans (opposite hn)
  let g := R.ending.trans mate.symm
  letI : Finite ι := Finite.of_injective (f ∘ P.left) (f.injective.comp P.left.injective)
  letI : Finite κ := Finite.of_injective (g ∘ Q.left) (g.injective.comp Q.left.injective)
  obtain ⟨H,K,hH,hK,avoid⟩ := Pairs.orient P Q f g
  obtain ⟨C⟩ := F (P.flags long H)
  obtain ⟨D⟩ := G (Q.flags long K)
  have hq := (L.below_middle hn).le
  let lo (z : ↥(lev n m)) := L.half C (f.symm z)
  let hi (z : ↥(lev n m)) := flip (R.half D (g.symm z))
  have low : Decomp (fun x => x.card ≤ m) lo := (L.half_part C hq).reindex f.symm
  have high : Decomp (fun x => m < x.card) hi := ((R.half_part D hq).reindex g.symm).dual hn
  have e (z) : (R.ending (g.symm z)).val = (π z).valᶜ := by
    change (R.ending (R.ending.symm (mate z))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have cross (z) (x y : Cube n) (hx : x ∈ lo z) (hy : y ∈ hi z) : x ⊆ y := by
    have a := L.half_le C hq (a:=f.symm z) hx
    have b := R.half_le D hq (a:=g.symm z) (mem_flip.mp hy)
    change x ⊆ (f (f.symm z)).val at a
    rw [Equiv.apply_symm_apply] at a
    rw [e,compl_subset_compl] at b
    exact a.trans ((hπ z).trans b)
  refine ⟨{ block := fun z => lo z ∪ hi z
            part := low.join high (fun x => iff_true_intro (le_or_gt x.card m) |>.symm)
              (by intros;omega) cross
            balance := ?_
            central := ?_ }⟩
  · intro z w
    have c := low.join_size high (by intros;omega)
    rw [c,c]
    dsimp only [lo,hi]
    rw [card_flip,card_flip]
    have a := match_lengths L R ht hs hH hK C D f g avoid z
    have b := match_lengths L R ht hs hH hK C D f g avoid w
    dsimp only at a b
    omega
  · intro z
    constructor
    · apply mem_union_left
      have a := L.half_end C (f.symm z)
      change (f (f.symm z)).val ∈ lo z at a
      rwa [Equiv.apply_symm_apply] at a
    apply mem_union_right
    apply mem_flip.mpr
    rw [← e]
    exact R.half_end _ _

/-- It suffices to build a single reusable half. The two choices of
exchangeable points are made jointly after the central matching is fixed. -/
theorem assemble (hn : n=2*m+1) (ht : ∀ a, τ a < h)
    (L : Band q h m τ rep) (F : Flexible q τ rep P long)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (CentralPartition π) :=
  assemble_two hn ht ht L L F F π hπ

end Furedi.Inner
