import RWRuns

/-!
# Exhaustion by integer intervals

Count the sites and all the offsets in the cut intervals in two
different coordinate systems. Pairwise separation and volume equality
then give one and only one occurrence of every site.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J : Type} {b : R → ℕ} {q : ℕ} {C : Cuts b q J}

def siteCoords (b : R → ℕ) (q : ℕ) : Site b q ≃ (Σ i, Fin (q + 1 - b i)) where
  toFun x := ⟨x.rod,⟨q - x.rank,by have := x.lower; have := x.upper; omega⟩⟩
  invFun a := ⟨a.1,q - a.2.val,by have := a.2.isLt; omega,Nat.sub_le _ _⟩
  left_inv x := by
    refine Site.ext rfl ?_
    dsimp
    have := x.upper
    omega
  right_inv := by
    rintro ⟨i,k⟩
    dsimp
    congr 1
    apply Fin.ext
    dsimp
    omega

lemma card_sites [Fintype R] (b : R → ℕ) (q : ℕ) :
    Fintype.card (Site b q) = ∑ i, (q + 1 - b i) := by
  rw [Fintype.card_congr (siteCoords b q),Fintype.card_sigma]
  simp

lemma Part.sum (f : Part → ℕ) :
    ∑ u, f u = f .head + (f .front + f .back) := by
  have hu : (univ : Finset Part) = {.head,.front,.back} := by
    ext u
    cases u <;> simp
  rw [hu]
  simp

namespace Cuts

abbrev Offsets (C : Cuts b q J) := Σ a : J × Part, Fin (C.run a.1 a.2).len

def read (C : Cuts b q J) (p : C.Offsets) : Site b q :=
  (C.run p.1.1 p.1.2).point p.2

namespace Packed
variable [Fintype J] [Fintype R] (D : C.Packed)
include D

lemma bijective : Function.Bijective C.read := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨⟨j,u⟩,i⟩ ⟨⟨k,v⟩,l⟩ e
    change (C.run j u).point i = (C.run k v).point l at e
    obtain ⟨rfl,rfl⟩ := D.common ((C.run j u).mem_point i)
      (k := k) (v := v) (by rw [e]; exact (C.run k v).mem_point l)
    have := (C.run j u).point_injective e
    subst l
    rfl
  rw [card_sites,← D.volume,Fintype.card_sigma,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Part.sum]
  simp only [Fintype.card_fin,Cuts.len,Cuts.demand,Cuts.run]

lemma occurs_once (x : Site b q) :
    ∑ j, ((C.head j).word.count x +
      ((C.front j).word.count x + (C.back j).word.count x)) = 1 := by
  let f : J × Part → ℕ := fun a => (C.run a.1 a.2).word.count x
  have eq : (∑ a, f a) = 1 := by
    obtain ⟨⟨⟨j,u⟩,i⟩,e⟩ := D.bijective.2 x
    have hx : x ∈ (C.run j u).word := by rw [← e]; exact (C.run j u).mem_point i
    rw [sum_eq_single_of_mem (j,u) (mem_univ _) ?_]
    · exact Nat.le_antisymm (List.nodup_iff_count_le_one.mp (C.run j u).nodup x)
        (List.count_pos_iff.mpr hx)
    rintro ⟨k,v⟩ _ hne
    apply List.count_eq_zero.mpr
    intro h
    exact hne (Prod.ext (D.common h hx).1 (D.common h hx).2)
  rw [Fintype.sum_prod_type] at eq
  simpa only [Part.sum,f,Cuts.run] using eq

end Packed
end Cuts

end
end Furedi.Outer.Rewire
