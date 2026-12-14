import OXStep

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R]

namespace Layout
def first {n : ℕ} (b : R → ℕ) (μ : Law Ω)
    (e : Ω → Row n 0 ≃ Live b 0)
    (h : Labels μ (fun o => (e o : Row n 0 → Live b 0))) :
    Layout n 0 b μ where
  key j hj := (show (0:ℕ)=j by omega) ▸ e
  law j hj := by
    obtain rfl : j=0 := by omega
    exact h
  step j hj := by omega

end Layout

local instance (priority := 3000) (b : R → ℕ) (r : ℕ) :
    DecidableEq (Live b r) := fun a d => Classical.propDecidable (a=d)

/-- Generate a single random collection of saturated chains for all fixed
template markings. All orders of all cylinder events are controlled. -/
theorem Inventory.layout (E : Inventory n q b) (hr : r≤q) :
    ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ μ : Law Ω, Nonempty (Layout n r b μ) := by
  induction r with
  | zero =>
    let e := Fintype.equivOfCardEq (E.size hr)
    refine ⟨Equiv.Perm (Live b 0),_,plain (Equiv.Perm (Live b 0)),⟨Layout.first b _
      (fun x => e.trans x) ?_⟩⟩
    exact copy_labels e
  | succ r ih =>
    obtain ⟨Ω,F,μ,⟨M⟩⟩ := ih (Nat.le_of_succ_le hr)
    have p := E.mid
    letI := steps_exist (Nat.choose_le_succ_of_lt_half_left (by omega : r<n/2))
    exact ⟨_,_,_,⟨M.successor E hr⟩⟩

namespace Layout
variable (M : Layout n q b μ)

def vertex (o : Ω) (x : Site b q) : Cube n :=
  ((M.key x.rank x.upper o).symm ⟨x.rod,x.lower⟩).val

@[simp] lemma vertex_rank (o : Ω) (x : Site b q) :
    (M.vertex o x).card = x.rank :=
  in_lev.mp ((M.key x.rank x.upper o).symm ⟨x.rod,x.lower⟩).property

lemma vertex_inj (o : Ω) : Function.Injective (M.vertex o) := by
  rintro ⟨a,r,l,h⟩ ⟨c,s,k,t⟩ e
  have y : r = s := by simpa only [vertex_rank] using congrArg Finset.card e
  subst s
  have eq : (⟨a,l⟩ : Live b r) = ⟨c,k⟩ :=
    (M.key r h o).symm.injective (Subtype.ext e)
  exact Site.ext (congrArg (fun p : Live b r => p.val) eq) rfl

def site (o : Ω) (j : ℕ) (hj : j≤q) (x : Row n j) : Site b q :=
  ⟨(M.key j hj o x).val,j,(M.key j hj o x).property,hj⟩

lemma site_vertex (o : Ω) (j : ℕ) (hj : j≤q) (x : Row n j) :
    M.vertex o (M.site o j hj x) = x.val :=
  congrArg (fun x : Row n j => x.val) ((M.key j hj o).symm_apply_apply _)

lemma onto (o : Ω) (x : Cube n) (hx : x.card≤q) :
    ∃ z : Site b q, M.vertex o z = x :=
  ⟨_,M.site_vertex o _ hx ⟨x,in_lev.mpr rfl⟩⟩

lemma up (o : Ω) (i : R) (u : ℕ) (l : b i≤u) (h : u<q) :
    M.vertex o ⟨i,u,l,h.le⟩ ⊆ M.vertex o ⟨i,u+1,Nat.le_succ_of_le l,h⟩ := by
  have w := M.step u h o ((M.key u h.le o).symm ⟨i,l⟩)
  rw [Equiv.apply_symm_apply] at w
  exact w

lemma monotone (o : Ω) (x y : Site b q) (h : Site.follows x y) :
    M.vertex o x ⊆ M.vertex o y := by
  rcases x with ⟨i,r,l,a⟩
  rcases y with ⟨k,u,w,d⟩
  obtain ⟨rfl,m⟩ : i=k ∧ r≤u := h
  induction u,m using Nat.le_induction with
  | base => exact Subset.rfl
  | succ u hu ih =>
    exact (ih (Nat.le_of_succ_le d) (l.trans hu)).trans (M.up o _ _ _ d)

end Layout

end
end Furedi.Outer
