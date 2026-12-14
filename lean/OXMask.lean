import OXBits

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R]

namespace Layout
variable (M : Layout n q b μ)

def mask (P : Site b q → Prop) (o : Ω) (z : Cube n) :=
  ∃ x, M.vertex o x = z ∧ P x

lemma labeled (P : Site b q → Prop) (o : Ω) (x : Site b q) :
    M.mask P o (M.vertex o x) ↔ P x := by
  refine ⟨?_,fun m => ⟨x,rfl,m⟩⟩
  rintro ⟨y,e,a⟩
  exact (M.vertex_inj o e) ▸ a

def input (P : Site b q → Prop) (hr : r≤q) : Finset (Live b r) :=
  univ.filter fun i => P ⟨i.val,r,i.property,hr⟩

lemma read (P : Site b q → Prop) (hr : r≤q) (o : Ω) (x : Row n r) :
    M.mask P o x.val ↔ M.key r hr o x ∈ input P hr := by
  have v := M.labeled P o (M.site o r hr x)
  rw [M.site_vertex] at v
  simpa only [input,mem_filter,mem_univ,true_and] using v

lemma label_sum (P : Site b q → Prop) (hr : r≤q) (o : Ω) :
    fraction (M.mask P) (lev n r) o = freq (input P hr) := by
  have c : (lev n r).card = Fintype.card (Live b r) :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr (M.key r hr o))
  unfold fraction freq mass
  rw [c, ←sum_attach]
  refine congrArg (· / (Fintype.card (Live b r):ℝ)) (Eq.trans ?_
    (mark_mass (input P hr) (M.key r hr o)))
  refine sum_congr rfl (fun i _ => ?_)
  rw [M.read P hr o]

lemma mask_flat (P : Site b q → Prop) : Flat μ (M.mask P) := by
  intro r
  by_cases e : r≤q
  · refine ⟨_,?_,M.label_sum P e⟩
    refine transport_cylinder (M.law r e (input P e))
      Subtype.val Subtype.val_injective ?_ (fun o x _ => M.read P e o x)
    ext x
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨i,rfl⟩;exact i.property,fun m => ⟨⟨x,m⟩,rfl⟩⟩
  refine ⟨0,no_marks _ _ _ ?_⟩
  rintro o x h ⟨a,rfl,_⟩
  rw [in_lev,M.vertex_rank] at h
  exact e (h ▸ a.upper)

end Layout

lemma Flat.dual {Y : Ω → Cube n → Prop} (h : Flat μ Y) :
    Flat μ (fun o x => Y o xᶜ) := by
  intro r
  by_cases e : r≤n
  · have eq : (lev n (n-r)).image (fun x => xᶜ) = lev n r := by
      ext x
      simp only [mem_image,in_lev]
      constructor
      · rintro ⟨i,q,rfl⟩
        rw [cube_compl_card,q,Nat.sub_sub_self e]
      exact fun a => ⟨xᶜ,by rw [cube_compl_card,a],compl_compl _⟩
    obtain ⟨d,c,f⟩ := h (n-r)
    refine ⟨d,transport_cylinder c (fun x => xᶜ) compl_injective eq
      (by intro o i _;simp),?_⟩
    intro o
    rw [←f o,←eq]
    simp only [fraction,mass,sum_image compl_injective.injOn,compl_compl,
      card_image_of_injective _ compl_injective]
  refine ⟨0,no_marks _ _ _ ?_⟩
  intro o x hx
  exact (e ((in_lev.mp hx).symm.trans_le (cube_card_le x))).elim

end
end Furedi.Outer
