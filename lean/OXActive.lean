import OXDefs
import NCScatter

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

def older (b : R → ℕ) (r : ℕ) : Live b r ↪ Live b (r+1) where
  toFun x := ⟨x.val,Nat.le_succ_of_le x.property⟩
  inj' _ _ e := Subtype.ext (congrArg (fun u : Live b (r+1) => u.val) e)

def evolve (b : R → ℕ) (r : ℕ) :
    (Live b r ⊕ New b (r+1)) ≃ Live b (r+1) where
  toFun := Sum.elim (older b r) (fun i => ⟨i.val,i.property.le⟩)
  invFun i := if h : b i.val ≤ r then .inl ⟨i.val,h⟩ else
    .inr ⟨i.val,by have := i.property;omega⟩
  left_inv := by
    rintro (i|i)
    · simp only [Sum.elim_inl]
      rw [dif_pos (show b (older b r i).val ≤ r from i.property)]
      rfl
    simp only [Sum.elim_inr]
    rw [dif_neg (show ¬b i.val ≤ r by have := i.property;omega)]
  right_inv := by
    intro i
    dsimp only
    split <;> rfl

variable [Fintype R]
lemma row_size (n r : ℕ) : Fintype.card (Row n r) = n.choose r := by
  unfold Row
  rw [Fintype.card_coe,lev_card]

lemma Inventory.size (h : Inventory n q b) (hr : r≤q) :
    Fintype.card (Row n r) = Fintype.card (Live b r) :=
  (row_size n r).trans (h.count r hr).symm

lemma Inventory.new_size (h : Inventory n q b) (hr : r<q) :
    Fintype.card (Row n (r+1)) = Fintype.card (Row n r) + Fintype.card (New b (r+1)) := by
  rw [h.size hr, h.size (Nat.le_of_lt hr), ←Fintype.card_congr (evolve b r),Fintype.card_sum]

lemma Inventory.inhabited (h : Inventory n q b) (hr : r≤q) : Nonempty (Row n r) :=
  Fintype.card_pos_iff.mp (by rw [row_size];apply Nat.choose_pos;have := h.mid;omega)

structure Layout (n q : ℕ) (b : R → ℕ) (μ : Law Ω) where
  key : ∀ r, r≤q → Ω → Row n r ≃ Live b r
  law : ∀ r (hr:r≤q), Labels μ (fun o => (key r hr o : Row n r → Live b r))
  step : ∀ r (hr:r<q) o (x : Row n r),
    x.val ⊆ ((key (r+1) hr o).symm (older b r (key r hr.le o x))).val

lemma old_labels {L D B : Type} [Fintype D] [Fintype B]
    (ν : Law D) (E : L → B → Prop) [Fintype L] [Nonempty (Place E)]
    {T : Type} [Fintype T] {f : Ω → T → R} (h : Labels μ f) :
    Labels (together (plain (Place E)) (together μ ν)) (fun o => f o.2.1) := by
  intro U
  obtain ⟨a,c,d,e⟩ := h U
  refine ⟨a,c,?_,?_⟩
  · intro V _
    exact le_trans (le_of_eq ((law_snd _ _ (fun p : Ω × D => allHit (tagged U f) V p.1)).trans
      (law_fst μ ν _))) (d V (subset_univ V))
  intro V _
  exact le_trans (le_of_eq ((law_snd _ _ (fun p : Ω × D => noneHit (tagged U f) V p.1)).trans
    (law_fst μ ν _))) (e V (subset_univ V))

end
end Furedi.Outer
