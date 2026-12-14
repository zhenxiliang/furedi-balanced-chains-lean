import OXMeet
import RWFlexible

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
include d

variable {G₁ G₂ : Type} [Fintype G₁] [Fintype G₂] {K₁ : G₁ → Type} {K₂ : G₂ → Type}
    [∀ g,Fintype (K₁ g)] [∀ g,Fintype (K₂ g)]

theorem central (low₁ high₁ : ∀ g,K₁ g ↪ Site b q) (low₂ high₂ : ∀ g,K₂ g ↪ Site b q)
    (jumps₁ : ∀ g, Jump n (low₁ g) (high₁ g)) (jumps₂ : ∀ g, Jump n (low₂ g) (high₂ g))
    (hc : Fintype.card G₁ + Fintype.card G₂ ≤ n^3)
    (f : ∀ le : Site b q → Site b q → Prop,
      (∀ {x y z},le x y → le y z → le x z) → (∀ x y,Site.follows x y → le x y) →
        Joined le low₁ high₁ → Joined le low₂ high₂ → AbstractFlexible le τ rep P long)
    (π : Row n m ≃ Row n (m+1)) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  obtain ⟨Ω,F,μ,⟨M⟩⟩ := d.inv.layout le_rfl
  have a := joined_budget M low₁ high₁ jumps₁ (by omega)
  have c := joined_budget M low₂ high₂ jumps₂ (by omega)
  obtain ⟨o,good,b,e⟩ := ((d.ready_budget M).pair (a.pair c)).obtain (by norm_num)
  exact d.solve M o good (f (LayoutOrder M o) (fun g k => Subset.trans g k)
    (M.monotone o) b e) π hπ

open Rewire
variable {J : Type} [Fintype J] {C : Cuts b q J} {tag : J → Token ι A}

/-- A finite template, prior to any geometric matches, suffices to
extend every prescribed inclusion matching of the two central ranks. -/
theorem wired (W : Wiring C G₁ K₁ G₂ K₂) (V : C.Valid tag τ rep P long)
    (jumps₁ : ∀ g, Jump n (W.low₁ g) (W.high₁ g))
    (jumps₂ : ∀ g, Jump n (W.low₂ g) (W.high₂ g))
    (hc : Fintype.card G₁ + Fintype.card G₂ ≤ n^3)
    (π : Row n m ≃ Row n (m+1)) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  d.central W.low₁ W.high₁ W.low₂ W.high₂ jumps₁ jumps₂ hc (W.flexible V) π hπ

theorem wired_minimum (W : Wiring C G₁ K₁ G₂ K₂) (V : C.Valid tag τ rep P long)
    (jumps₁ : ∀ g, Jump n (W.low₁ g) (W.high₁ g))
    (jumps₂ : ∀ g, Jump n (W.low₂ g) (W.high₂ g))
    (hc : Fintype.card G₁ + Fintype.card G₂ ≤ n^3) : BalancedMin n := by
  obtain ⟨π,v⟩ := Inner.central_matching d.odd
  obtain ⟨U⟩ := d.wired W V jumps₁ jumps₂ hc π v
  exact U.balanced d.odd

theorem direct_central (s : J → Run b q) (packed : (Cuts.simple s).Packed)
    (V : (Cuts.simple s).Valid tag τ rep P long)
    (π : Row n m ≃ Row n (m+1)) (hπ : ∀ z,z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  d.no_jump_central (Cuts.simple_flexible s packed V) π hπ

theorem direct_minimum (s : J → Run b q) (packed : (Cuts.simple s).Packed)
    (V : (Cuts.simple s).Valid tag τ rep P long) : BalancedMin n :=
  d.no_jump (Cuts.simple_flexible s packed V)

end Tickets

end
end Furedi.Outer
