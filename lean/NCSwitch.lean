import NCTrail

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {L R : Type} {E : L → R → Prop}

namespace Place
variable {f g : Place E} {y : R} {i j : L}

lemma along {P : L → Prop} (b : ∀ a, f a = y → P a)
    (s : ∀ i j, P i → g i = f j → P j) (q : f.trail g y i) : P i := by
  obtain ⟨a,h,c⟩ := q
  induction c with
  | refl => exact b a h
  | tail _ t ih => exact s _ _ ih t

variable (hg : ¬g.hits y)

lemma reached (f : Place E) (i : L) :
    (f.first g hg).trail (f.second g hg) y i → f.trail g y i := by
  apply along
  · intro a b
    rw [first_at] at b
    split at b
    · assumption
    exact (hg ⟨a,b⟩).elim
  intro a b h e
  rw [second_at,if_pos h,first_at] at e
  split at e
  · assumption
  rwa [←g.inj e]

lemma untouched (f : Place E) (i : L) :
    (f.first g hg).trail (f.second g hg) y i ↔ f.trail g y i := by
  refine ⟨reached hg f i,?_⟩
  apply along
  · intro a e
    exact start (by rw [first_at,if_pos (start e g),e]) _
  intro a b h e
  have A := reached hg f a h
  exact travel h (by rw [first_at,second_at,if_pos A,if_pos (travel A e),e])

def switched (f g : Place E) (y : R) : Place E × Place E :=
  if h : g.hits y then (f,g) else (f.first g h,f.second g h)

lemma switched_left (f : Place E) :
    switched (f.first g hg) (f.second g hg) y = (f,g) := by
  rw [switched,dif_neg (second_miss hg f)]
  refine Prod.ext (ext ?_) (ext ?_)
  · intro j
    dsimp only
    rw [first_at,untouched,first_at,second_at]
    split <;> rfl
  intro j
  dsimp only
  rw [second_at,untouched,first_at,second_at]
  split <;> rfl

lemma inv (y : R) : Function.Involutive
    (fun pair : Place E × Place E => switched pair.1 pair.2 y) := by
  rintro ⟨f,g⟩
  change switched (switched f g y).1 (switched f g y).2 y = (f,g)
  by_cases h : g.hits y
  · simp [switched,h]
  have e : switched f g y = (f.first g h,f.second g h) := dif_neg h
  rw [e]
  exact switched_left h f

end Place

end
end Furedi.Concentration
