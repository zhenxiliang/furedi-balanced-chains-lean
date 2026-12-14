import NCAction
import UCells
import UHall
import FSym

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

abbrev Row (n r : ℕ) := ↥(lev n r)

def Step (n r : ℕ) (x : Row n r) (y : Row n (r+1)) : Prop := x.val ⊆ y.val

lemma steps_exist (hr : n.choose r ≤ n.choose (r+1)) : Nonempty (Place (Step n r)) := by
  let U := lev n r
  let V := lev n (r+1)
  let T := fun x : Row n r => univ.filter (Step n r x)
  have h : ∀ s : Finset (Row n r), s.card ≤ (s.biUnion T).card := by
    intro s
    by_cases e : s.Nonempty
    · let a : Finset (Cube n) := s.image Subtype.val
      have sub : a ⊆ U := by
        intro b m
        obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact i.property
      have up : V.filter (fun y => ∃ x∈a,x⊂y) ⊆ (s.biUnion T).image Subtype.val := by
        intro y m
        obtain ⟨k,x,hx,xy⟩ := mem_filter.mp m
        obtain ⟨i,p,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨⟨y,k⟩,mem_biUnion.mpr
          ⟨i,p,mem_filter.mpr ⟨mem_univ _,xy.1⟩⟩,rfl⟩
      have m := Shadow.full n r a sub
      have nz : 0 < U.card := card_pos.mpr (e.image Subtype.val |>.mono sub)
      have le : U.card ≤ V.card := by simpa [U,V]
      rw [←card_image_of_injective s Subtype.val_injective]
      apply Nat.le_of_mul_le_mul_left _ nz
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ le).trans (m.trans (Nat.mul_le_mul_left _
        ((card_le_card up).trans card_image_le)))
    simp [not_nonempty_iff_eq_empty.mp e]
  obtain ⟨f,inj,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp h
  exact ⟨⟨f,inj,fun i => (mem_filter.mp (v i)).2⟩⟩

def actRow (r : ℕ) (σ : Furedi.Perm n) : Equiv.Perm (Row n r) :=
  (act σ).subtypeEquiv (p:=fun x => x∈lev n r) (q:=fun x => x∈lev n r) (by simp)

lemma step_cylinder [Nonempty (Place (Step n r))] :
    Cylinder (plain (Place (Step n r))) Place.hits univ
      ((n.choose r:ℝ)/n.choose (r+1)) := by
  have g : ∀ a∈(univ : Finset (Row n (r+1))),∀ b∈(univ : Finset (Row n (r+1))),
      ∃ d : Equiv.Perm (Row n r),∃ σ : Equiv.Perm (Row n (r+1)),
      (∀ i j, Step n r (d i) (σ j) ↔ Step n r i j) ∧ σ a=b := by
    intro a _ b _
    obtain ⟨s,hs⟩ := permute ((in_lev.mp a.property).trans (in_lev.mp b.property).symm)
    refine ⟨actRow r s,actRow (r+1) s,fun i j => act_le _ _ _,Subtype.ext hs⟩
  simpa only [Row,card_univ,Fintype.card_coe,lev_card] using
    Place.symmetric (E:=Step n r) (fun _ _ _ => mem_univ _) g

end
end Furedi.Concentration
