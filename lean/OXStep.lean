import OXActive

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 185000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] {t : ℕ}

def append {F : ℕ → Type} (f : ∀ j,j≤r → F j) (z : F (r+1)) (j : ℕ) (hj : j≤r+1) : F j :=
  if h : j ≤ r then f j h else (show r+1=j by omega) ▸ z

lemma append_left {F : ℕ → Type} (f : ∀ j,j≤r → F j) (z : F (r+1)) (h : j≤r) :
    append f z j (Nat.le_succ_of_le h) = f j h :=
  dif_pos h

lemma append_right {F : ℕ → Type} (f : ∀ j,j≤r → F j) (z : F (r+1)) :
    append f z (r+1) le_rfl = z := by
  simp [append]

namespace Layout
variable (M : Layout n r b μ) (E : Inventory n q b) (hr : r<q)
abbrev Event (n : ℕ) (b : R → ℕ) (r : ℕ) (Ω : Type) :=
  Place (Step n r) × Ω × Equiv.Perm (New b (r+1))

def next (E : Inventory n q b) (hr : r<q)
    (o : Event n b r Ω) : Row n (r+1) ≃ Live b (r+1) :=
  (splitter o.1 (E.new_size hr)).trans
    ((Equiv.sumCongr (M.key r le_rfl o.2.1) o.2.2).trans (evolve b r))

lemma next_key (o : Event n b r Ω) (x : Row n r) :
    M.next E hr o (o.1 x) = older b r (M.key r le_rfl o.2.1 x) := by
  unfold next
  rw [Equiv.trans_apply,split_apply]
  rfl

lemma next_link (o : Event n b r Ω) (x : Row n r) :
    x.val ⊆ ((M.next E hr o).symm (older b r (M.key r le_rfl o.2.1 x))).val := by
  rw [←M.next_key E hr o x,Equiv.symm_apply_apply]
  exact o.1.valid x

-- Keep the generic permutation type's equality decision constant on
-- subtypes as well, avoiding an expensive change of Fintype instances.
local instance (priority := 3000) (b : R → ℕ) (r : ℕ) :
    DecidableEq (New b r) := fun a d => Classical.propDecidable (a=d)

variable [Nonempty (Place (Step n r))]

lemma new_law : Labels (spread μ (Step n r) (New b (r+1)))
    (fun o => (M.next E hr o : Row n (r+1) → Live b (r+1))) := by
  letI := E.inhabited hr
  let e : Live b r ≃ Row n r := (Fintype.equivOfCardEq (E.size hr.le)).symm
  have c : Cylinder (plain (Place (Step n r))) Place.hits univ
      ((Fintype.card (Row n r):ℝ)/Fintype.card (Row n (r+1))) := by
    rw [row_size,row_size]
    exact step_cylinder
  exact (advance (M.law r le_rfl) e (E.new_size hr) c).relabel (evolve b r)

def successor (E : Inventory n q b) (hr : r<q) :
    Layout n (r+1) b (spread μ (Step n r) (New b (r+1))) where
  key := append (F:=fun j => Event n b r Ω → Row n j ≃ Live b j)
    (fun j hj o => M.key j hj o.2.1) (M.next E hr)
  law j hj := by
    rcases hj.eq_or_lt with a|a
    · subst j
      rw [append_right]
      exact M.new_law E hr
    rw [append_left _ _ (Nat.le_of_lt_succ a)]
    exact old_labels (plain (Equiv.Perm (New b (r+1)))) (Step n r) (M.law j _)
  step j hj o x := by
    rw [append_left _ _ (Nat.le_of_lt_succ hj)]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with a|a
    · subst j
      rw [append_right]
      exact M.next_link E hr o x
    rw [append_left _ _ a]
    exact M.step j a o.2.1 x

end Layout

end
end Furedi.Outer
