import RWRouting
import RWPacked

/-!
# Read the reconnected segments from top to bottom

The sequence occupying slot j consists of the original head of j, the
front selected in round two and the back selected for that front in
round one. No vertex of an intermediate transport layer is inserted.
-/
namespace Furedi.Outer.Rewire.Route
open Finset
open scoped Classical
noncomputable section

variable {R J : Type} {b : R → ℕ} {q : ℕ} {C : Cuts b q J}
    {le : Site b q → Site b q → Prop}
    (D : Route C le) {x : Site b q}

def tail (j : J) : List (Site b q) :=
  (C.front j).word ++ (C.back (D.μ j)).word

def word (j : J) : List (Site b q) :=
  (C.head j).word ++ D.tail (D.ν j)

@[simp] lemma length_tail (j : J) : (D.tail j).length = C.demand j := by
  rw [tail,List.length_append,Run.length_word,Run.length_word,D.backLen]
  rfl

@[simp] lemma length_word (j : J) : (D.word j).length = C.len j := by
  rw [word,List.length_append,Run.length_word,length_tail,D.tailLen]
  rfl

lemma pos_tail {j : J} (hx : x ∈ D.tail j) : 0 < C.demand j :=
  (D.length_tail j) ▸ List.length_pos_of_mem hx

lemma pos {j : J} (hx : x ∈ D.word j) : 0 < C.len j :=
  (D.length_word j) ▸ List.length_pos_of_mem hx

/-- The low endpoints needed for round two are known before round one. -/
lemma first_tail (j : J) (h : 0 < (C.front j).len) (hne : D.tail j ≠ []) :
    (D.tail j).head hne = (C.front j).first h := by
  have hf : (C.front j).word ≠ [] := by
    intro e
    have := (C.front j).length_word
    rw [e,List.length_nil] at this
    omega
  exact (List.head_append_left hf).trans ((C.front j).head_word hf h)

/-- For supplements the front stays in place. For local segments the
head stays in place regardless of which tail is chosen. -/
lemma first_word (j : J) (h : 0 < C.len j) (hne : D.word j ≠ []) :
    (D.word j).head hne = C.first j h := by
  unfold Cuts.first
  split
  next hh =>
    have he : (C.head j).word ≠ [] := by
      intro e
      have := (C.head j).length_word
      rw [e,List.length_nil] at this
      omega
    exact (List.head_append_left he).trans ((C.head j).head_word he hh)
  next hh =>
    have hz : (C.head j).len = 0 := by omega
    have he : (C.head j).word = [] := List.length_eq_zero_iff.mp
      ((C.head j).length_word.trans hz)
    unfold word at *
    simp only [he,List.nil_append,D.supplement j hz] at *
    exact D.first_tail j _ _

lemma occurs_once [Fintype J] [Fintype R] (packed : C.Packed) (x : Site b q) :
    ∑ j, (D.word j).count x = 1 := by
  have h := packed.occurs_once x
  simp only [word,List.count_append,sum_add_distrib]
  rw [Equiv.sum_comp D.ν (fun j => (D.tail j).count x)]
  simp only [tail,List.count_append,sum_add_distrib]
  rw [Equiv.sum_comp D.μ (fun j => (C.back j).word.count x)]
  simpa only [sum_add_distrib] using h

variable (ht : ∀ {x y z}, le x y → le y z → le x z)
    (hr : ∀ x y, Site.follows x y → le x y)
include ht hr

lemma tail_descending (j : J) : (D.tail j).Pairwise (fun x y => le y x) := by
  refine List.pairwise_append.mpr
    ⟨(C.front j).descending.imp (hr _ _),(C.back (D.μ j)).descending.imp (hr _ _),?_⟩
  intro x hx y hy
  have hh := (C.front j).pos hx
  have hl := (C.back (D.μ j)).pos hy
  exact ht (hr _ _ ((C.back (D.μ j)).from_first hy hl))
    (ht (D.edge₁ j hl hh) (hr _ _ ((C.front j).to_last hx hh)))

lemma descending (j : J) : (D.word j).Pairwise (fun x y => le y x) := by
  refine List.pairwise_append.mpr
    ⟨(C.head j).descending.imp (hr _ _),D.tail_descending ht hr _,?_⟩
  intro x hx y hy
  have hh := (C.head j).pos hx
  have hl := Cuts.front_pos (D.pos_tail hy)
  letI : IsRefl (Site b q) (fun x y => le y x) := ⟨fun z => hr z z ⟨rfl,le_rfl⟩⟩
  have he : le y ((D.tail (D.ν j)).head (List.ne_nil_of_mem hy)) :=
    (D.tail_descending ht hr _).rel_head hy
  rw [D.first_tail _ hl] at he
  exact ht he (ht (D.edge₂ j hl hh) (hr _ _ ((C.head j).to_last hx hh)))

lemma below {j : J} (hx : x ∈ D.word j) (h : 0 < C.len j) :
    le x (C.first j h) := by
  letI : IsRefl (Site b q) (fun x y => le y x) := ⟨fun z => hr z z ⟨rfl,le_rfl⟩⟩
  rw [← D.first_word j h (List.ne_nil_of_mem hx)]
  exact (D.descending ht hr j).rel_head hx

lemma chain {j : J} {y : Site b q} (hx : x ∈ D.word j) (hy : y ∈ D.word j) :
    le x y ∨ le y x := by
  by_cases h : x = y
  · subst y
    exact Or.inl (hr x x ⟨rfl,le_rfl⟩)
  have hp : (D.word j).Pairwise (fun a c => le a c ∨ le c a) :=
    (D.descending ht hr j).imp (fun he => Or.inr he)
  exact List.Pairwise.forall (fun _ _ e => Or.symm e) hp hx hy h

end
end Furedi.Outer.Rewire.Route
