import RWJump
import OXTemplate

/-!
# Application to higher dimensions

The input here consists only of the rank profile, integer cuts,
labels and numerical reserve/window checks. All endpoint embeddings
and matchings are discharged by the reduction and the geometric
lemmas, without making the labels depend on any matching.
-/
namespace Furedi.Outer.Rewire.Sweep.Ready
open BooleanExtensions
open scoped Classical
noncomputable section

variable {R J S A ι : Type} {b : R → ℕ} {q h m n B : ℕ}
    [Fintype R] [Fintype J] [Fintype S] [Fintype A]
    {D : Sweep b q J S} {tag : J → Token ι A} {τ : A → ℕ}
    {top : R ↪ A} {rep : A → Site b q} {P : Inner.Pairs ι A} {long : Bool}
    (H : D.Ready n h B) (tickets : Tickets n m h b τ top rep)
    (V : D.cuts.Valid tag τ rep P long)
include H tickets V

theorem central (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  tickets.wired H.wiring V H.jump₁ H.jump₂ H.groups π hπ

theorem minimum : BalancedMin n :=
  tickets.wired_minimum H.wiring V H.jump₁ H.jump₂ H.groups

end
end Furedi.Outer.Rewire.Sweep.Ready
