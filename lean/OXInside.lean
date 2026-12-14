import OXRequest
import INBalanced

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] [Fintype A] {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}
    {P : Inner.Pairs ι A} {long : Bool}
namespace Tickets
variable (d : Tickets n m h b τ top rep) (M : Layout n q b μ)

def issue (d : Tickets n m h b τ top rep) (M : Layout n q b μ) (u : ℕ) (hu : u∈Ico q m) :
    ShadowTask μ n u ↥(reserve τ top q u) where
  zone := d.valid_zone hu
  X o i := M.vertex o (rep i.val)
  left := M.layer τ top rep u 1
  right := M.layer τ top rep u 2
  size := d.reserve_size hu
  support o i := by
    rw [M.vertex_rank]
    exact (rep i.val).upper.trans (mem_Ico.mp hu).1
  copies := d.split_copies M hu
  pattern := d.sparse M hu

def ready (o : Ω) :=
  ∀ u ∈ Ico q m, Inner.Step τ (M.vertex o ∘ rep) (d.lead M o) u

lemma ready_budget : Budget μ (d.ready M) (68/100) := by
  have inner := shadow_tasks (A:=fun u => ↥(reserve τ top q u)) (d.issue M) d.dim
  refine inner.map ?_
  intro o success u hu
  unfold Inner.Step
  rw [d.extra]
  exact success u hu

def LayoutOrder (M : Layout n q b μ) (o : Ω) (x y : Site b q) : Prop :=
  M.vertex o x ⊆ M.vertex o y

lemma solve (o : Ω) (ok : d.ready M o)
    (flex : AbstractFlexible (LayoutOrder M o) τ rep P long)
    (π : Row n m ≃ Row n (m+1)) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have f := flex.realize (M.vertex o) (M.vertex_inj o)
    (q:=q) (fun x => by rw [M.vertex_rank];exact x.upper) (M.onto o)
    (fun _ _ a => a)
  exact Inner.central_of_steps d.odd d.cut d.depth d.kind (fun _ => d.zero _) (d.head_position M o)
    ok f π hπ

include d in
theorem no_jump_central (f : ∀ le : Site b q → Site b q → Prop,
    (∀ {x y z},le x y → le y z → le x z) → (∀ x y,Site.follows x y → le x y) →
      AbstractFlexible le τ rep P long)
    (π : Row n m ≃ Row n (m+1)) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  obtain ⟨Ω,F,μ,⟨M⟩⟩ := d.inv.layout le_rfl
  obtain ⟨o,good⟩ := (d.ready_budget M).obtain (by norm_num)
  exact d.solve M o good (f (LayoutOrder M o) (fun a c => Subset.trans a c)
    (M.monotone o)) π hπ

include d in
theorem no_jump (f : ∀ le : Site b q → Site b q → Prop,
    (∀ {x y z},le x y → le y z → le x z) → (∀ x y,Site.follows x y → le x y) →
      AbstractFlexible le τ rep P long) :
    BalancedMin n := by
  obtain ⟨π,hπ⟩ := Inner.central_matching d.odd
  obtain ⟨C⟩ := d.no_jump_central f π hπ
  exact C.balanced d.odd

end Tickets

end
end Furedi.Outer
