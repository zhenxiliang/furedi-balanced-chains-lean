import NCUniform

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {L R : Type} {E : L → R → Prop}

namespace Place
variable [Fintype L] [Fintype R] [Nonempty (Place E)] {y : R} {U : Finset R}
local notation "π₀" => plain (Place E)
local notation "H" => (hits (E:=E))

lemma negative_up (ne : y∉U) :
    (π₀).prob (fun w => H w y ∧ allHit H U w) ≤
      (π₀).prob (fun w => H w y) * (π₀).prob (allHit H U) := by
  let A (f : Place E) := f.hits y
  let B := allHit H U
  have e : (π₀).prob (fun w => A w ∧ B w)*(π₀).prob (fun w => ¬A w) ≤
      (π₀).prob A * (π₀).prob (fun w => ¬A w ∧ B w) := by
    refine rearrange (inv y) ?_
    intro a b good miss
    dsimp only [A,B] at *
    simp only [switched,dif_neg miss]
    refine ⟨first_hit miss good.1,second_miss miss _,?_⟩
    intro x m
    exact retained miss (good.2 x m) (by rintro rfl;exact ne m)
  rw [prob_flip] at e
  have s := split_event π₀ A B
  change (π₀).prob (fun w => A w ∧ B w) ≤ (π₀).prob A * (π₀).prob B
  rw [←s];linarith only [e]

lemma negative_down (ne : y∉U) :
    (π₀).prob (fun w => ¬H w y ∧ noneHit H U w) ≤
      (π₀).prob (fun w => ¬H w y) * (π₀).prob (noneHit H U) := by
  let A (f : Place E) := f.hits y
  let B := noneHit H U
  have e : (π₀).prob A * (π₀).prob (fun w => ¬A w ∧ B w) ≤
      (π₀).prob (fun w => A w ∧ B w)*(π₀).prob (fun w => ¬A w) := by
    refine rearrange (inv y) ?_
    intro a b good miss
    dsimp only [A,B] at *
    simp only [switched,dif_neg miss.1]
    refine ⟨⟨first_hit miss.1 good,?_⟩,second_miss miss.1 _⟩
    intro x m
    exact avoided miss.1 _ (miss.2 x m) (by rintro rfl;exact ne m)
  rw [prob_flip] at e
  have s := split_event π₀ A B
  change (π₀).prob (fun w => ¬A w ∧ B w) ≤ (π₀).prob (fun w => ¬A w) * (π₀).prob B
  rw [prob_flip,←s];linarith only [e]

theorem negative (lo : 0≤p) (hi : p≤1)
    (eq : ∀ y∈U,(π₀).prob (fun f => H f y) = p) :
    Cylinder π₀ H U p := by
  refine ⟨lo,hi,marginal _ _ _ _ eq ?_,?_⟩
  · intro T _ y m ne
    rw [←eq y m];exact negative_up ne
  apply marginal π₀ (fun f i => ¬H f i)
  · intro y m
    rw [prob_flip,eq y m]
  intro T _ y m ne
  rw [←eq y m,←prob_flip]
  exact negative_down ne

end Place

end
end Furedi.Concentration
