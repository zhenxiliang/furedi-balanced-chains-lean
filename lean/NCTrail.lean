import NCBase

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {L R : Type} {E : L → R → Prop}

def Place (E : L → R → Prop) := {f : L → R // Function.Injective f ∧ ∀ i,E i (f i)}

namespace Place
instance [Fintype L] [Fintype R] : Fintype (Place E) := by unfold Place;infer_instance
instance : CoeFun (Place E) (fun _ => L → R) := ⟨fun p => p.val⟩

lemma inj (f : Place E) : Function.Injective f.val := f.2.1
lemma valid (f : Place E) (i) : E i (f i) := f.2.2 i
@[ext] lemma ext {f g : Place E} (e : ∀ i,f i = g i) : f=g := Subtype.ext (funext e)

def hits (f : Place E) (y : R) := ∃ i, f i = y
def trail (f g : Place E) (y : R) (i : L) : Prop :=
  ∃ a, f a = y ∧ Relation.ReflTransGen (fun k l => g k = f l) a i

variable {f g : Place E} {y : R} {i j : L}

lemma start (h : f i = y) (g : Place E) : f.trail g y i := ⟨i,h,.refl⟩

lemma travel (h : f.trail g y i) (e : g i = f j) : f.trail g y j := by
  obtain ⟨a,h,q⟩ := h
  exact ⟨a,h,q.tail e⟩

lemma prior (h : f.trail g y i) (ne : f i ≠ y) :
    ∃ j,f.trail g y j ∧ g j = f i := by
  obtain ⟨a,b,c⟩ := h
  rcases c.cases_tail with rfl|⟨j,r,t⟩
  · exact (ne b).elim
  exact ⟨j,⟨a,b,r⟩,t⟩

lemma same_side (hg : ¬g.hits y) (e : g i = f j) : f.trail g y i ↔ f.trail g y j := by
  refine ⟨fun h => travel h e,fun h => ?_⟩
  obtain ⟨k,b,t⟩ := prior h (fun q => hg ⟨i,e.trans q⟩)
  rwa [g.inj (e.trans t.symm)]

/-- Keep the alternating path from y and exchange the remaining components.
This choice of order makes the operation self-inverse. -/
def first (f g : Place E) {y : R} (hg : ¬g.hits y) : Place E := by
  refine ⟨fun i => if f.trail g y i then f i else g i,?_,?_⟩
  · intro i j e
    dsimp only at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact f.inj e
    · exact (b ((same_side hg e.symm).mpr a)).elim
    · exact (a ((same_side hg e).mpr b)).elim
    exact g.inj e
  intro i
  dsimp only
  split
  · exact f.valid i
  exact g.valid i

def second (f g : Place E) {y : R} (hg : ¬g.hits y) : Place E := by
  refine ⟨fun i => if f.trail g y i then g i else f i,?_,?_⟩
  · intro i j e
    dsimp only at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact g.inj e
    · exact (b ((same_side hg e).mp a)).elim
    · exact (a ((same_side hg e.symm).mp b)).elim
    exact f.inj e
  intro i
  dsimp only
  split
  · exact g.valid i
  exact f.valid i

variable (hg : ¬g.hits y)

lemma first_at (f : Place E) (i : L) :
    f.first g hg i = if f.trail g y i then f i else g i := rfl
lemma second_at (f : Place E) (i : L) :
    f.second g hg i = if f.trail g y i then g i else f i := rfl

lemma first_hit (hf : f.hits y) : (f.first g hg).hits y := by
  obtain ⟨i,h⟩ := hf
  exact ⟨i,by rw [first_at,if_pos (start h g),h]⟩

lemma second_miss (f : Place E) : ¬(f.second g hg).hits y := by
  rintro ⟨i,h⟩
  rw [second_at] at h
  split at h
  · exact hg ⟨i,h⟩
  next a => exact a (start h g)

variable {x' : R}
lemma retained (hf : f.hits x') (ne : x' ≠ y) : (f.second g hg).hits x' := by
  obtain ⟨i,rfl⟩ := hf
  by_cases b : f.trail g y i
  · obtain ⟨j,t,e⟩ := prior b ne
    exact ⟨j,by rw [second_at,if_pos t,e]⟩
  exact ⟨i,by rw [second_at,if_neg b]⟩

lemma avoided (f : Place E) (hx : ¬g.hits x') (ne : x' ≠ y) : ¬(f.first g hg).hits x' := by
  rintro ⟨i,rfl⟩
  rw [first_at] at ne hx
  split at hx <;> rename_i hi
  · rw [if_pos hi] at ne
    obtain ⟨j,_,e⟩ := prior hi ne
    exact hx ⟨j,e⟩
  exact hx ⟨i,rfl⟩

end Place

end
end Furedi.Concentration
