import OXSaturate
import NCTasks

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable {D B : Type} {Z : Ω → D → Prop} {Y : Ω → B → Prop} {p : ℝ}
    {U : Finset D} {V : Finset B}

lemma transport_cylinder [DecidableEq B] (c : Cylinder μ Z U p) (f : D → B) (hf : Function.Injective f)
    (hv : U.image f = V) (e : ∀ o, ∀ x∈U, Y o (f x) ↔ Z o x) :
    Cylinder μ Y V p := by
  have pull (S : Finset B) (sub : S⊆V) :
      ∃ A⊆U,A.image f = S := by
    refine ⟨U.filter (fun x => f x ∈ S),filter_subset _ _,?_⟩
    ext i
    simp only [mem_image,mem_filter]
    constructor
    · rintro ⟨d,⟨_,q⟩,rfl⟩;exact q
    intro m
    obtain ⟨d,z,rfl⟩ := mem_image.mp (hv.symm ▸ sub m : i∈U.image f)
    exact ⟨d,⟨z,m⟩,rfl⟩
  refine ⟨c.lo,c.hi,?_,?_⟩
  · intro S sub
    obtain ⟨A,m,rfl⟩ := pull S sub
    rw [card_image_of_injective _ hf]
    refine (μ.prob_le ?_).trans (c.up A m)
    exact fun o a x h => (e o x (m h)).mp (a (f x) (mem_image_of_mem f h))
  intro S sub
  obtain ⟨A,m,rfl⟩ := pull S sub
  rw [card_image_of_injective _ hf]
  refine (μ.prob_le ?_).trans (c.down A m)
  exact fun o a x h b => a (f x) (mem_image_of_mem f h) ((e o x (m h)).mpr b)

lemma no_marks (μ : Law Ω) (Z : Ω → D → Prop) (U : Finset D)
    (e : ∀ o,∀ x∈U, ¬Z o x) :
    Cylinder μ Z U 0 ∧ (∀ o, fraction Z U o = 0) := by
  refine ⟨⟨le_rfl,zero_le_one,?_,?_⟩,?_⟩
  · intro T sub
    rcases T.eq_empty_or_nonempty with z|⟨i,m⟩
    · simp [z,allHit,Law.prob]
    have empty : allHit Z T = fun _ => False := funext fun o =>
      propext (iff_false_intro fun h => e o i (sub m) (h i m))
    rw [empty]
    simp [Law.prob]
  · intro T _
    rw [sub_zero,one_pow,←prob_const μ]
    exact μ.prob_le (fun _ _ => trivial)
  intro o
  unfold fraction mass
  rw [sum_eq_zero (fun i m => by simp [indicator,e o _ m]),zero_div]

def Flat (μ : Law Ω) (Y : Ω → Cube n → Prop) : Prop :=
  ∀ r, ∃ d : ℝ,Cylinder μ Y (lev n r) d ∧ ∀ o, fraction Y (lev n r) o = d

variable {M : Ω → Cube n → Prop}
def Flat.sample (h : Flat μ M) : Sample μ n where
  bit := M
  density r := (h r).choose
  cyl r := (h r).choose_spec.1

lemma Flat.avg (h : Flat μ M) (r : ℕ) (o : Ω) :
    ExactFlow.avg (lev n r) (h.sample.fn o) = h.sample.density r :=
  (h r).choose_spec.2 o

end
end Furedi.Outer
