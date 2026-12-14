import OXInside
import EXFarBound

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] {K : Type} [Fintype K]

lemma count_once (f : K → Cube n) (hf : Function.Injective f) (x : Cube n) :
    counts f x = indicator (∃ i, f i = x) := by
  by_cases a : ∃ i, f i = x
  · rw [indicator,if_pos a]
    obtain ⟨i,rfl⟩ := a
    rw [counts,Nat.cast_eq_one,card_eq_one]
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton,hf.eq_iff]
  rw [indicator,if_neg a,counts,Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_not_mem]
  exact fun i e => a ⟨i,(mem_filter.mp e).2⟩

namespace Layout
variable (M : Layout n q b μ)

def endpoint (l : K ↪ Site b q) (o : Ω) := M.vertex o ∘ l

omit [Fintype K] in
lemma marked (l : K ↪ Site b q) :
    Flat μ (fun o x => ∃ i, M.endpoint l o i = x) := by
  have e : (fun o x => ∃ i,M.endpoint l o i=x) =
      M.mask (fun v => ∃ i,l i=v) := by
    funext o x
    exact propext ⟨by rintro ⟨i,rfl⟩; exact ⟨l i,rfl,i,rfl⟩,by
      rintro ⟨y,rfl,i,rfl⟩;exact ⟨i,rfl⟩⟩
  rw [e]
  exact M.mask_flat _

lemma marks_low (l : K ↪ Site b q) (o : Ω) :
    counts (M.endpoint l o) = (M.marked l).sample.fn o :=
  funext fun x => count_once _ ((M.vertex_inj o).comp l.injective) x

lemma marks_high (l : K ↪ Site b q) (o : Ω) :
    counts (fun i => (M.endpoint l o i)ᶜ) = (M.marked l).dual.sample.fn o := by
  funext x
  rw [count_once (fun i => (M.endpoint l o i)ᶜ) (compl_injective.comp ((M.vertex_inj o).comp l.injective))]
  change indicator (∃ i,(M.endpoint l o i)ᶜ = x) = indicator (∃ i,M.endpoint l o i = xᶜ)
  have e (i) : (M.endpoint l o i)ᶜ = x ↔ M.endpoint l o i = xᶜ :=
    ⟨fun v => by rw [←v,compl_compl],fun v => by rw [v,compl_compl]⟩
  simp only [e]

omit [Fintype K] in
@[simp] lemma endpoint_rank (l : K ↪ Site b q) (o : Ω) (i : K) :
    (M.endpoint l o i).card = (l i).rank := M.vertex_rank _ _

end Layout

def many_ranks {Z : Ω → Cube n → Prop} (h : Flat μ Z)
    (X : Ω → K → Cube n) (zone : FarZone n u) (size : 2*W n ≤ Fintype.card K * n^2)
    (eq : ∀ o, counts (X o) = h.sample.fn o) (supp : ∀ o i, (X o i).card + 4 ≤ u) :
    EndSample μ n u K X (1/2) where
  Y := h.sample
  ranks := range (u-4+1)
  le r hr := by rw [mem_range] at hr;omega
  support o i := by have := supp o i;omega
  eq := eq
  cost o v := by
    apply far9_side (p:=h.sample.density) zone (supp o) size
    · rw [eq]
      exact fun r _ => h.avg r o
    rw [eq]
    exact v

end
end Furedi.Outer
