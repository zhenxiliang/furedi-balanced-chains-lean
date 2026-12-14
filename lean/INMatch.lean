import INCentral
import EXShadow

/-! A central perfect matching exists in every odd dimension. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}

theorem central_matching (hn : n=2*m+1) :
    ∃ π : ↥(lev n m) ≃ ↥(lev n (m+1)), ∀ z, z.val ⊆ (π z).val := by
  let X : Empty → Cube n := Empty.elim
  have c : n.choose m + Fintype.card Empty = n.choose (m+1) := by
    rw [Fintype.card_empty,add_zero,← Nat.choose_symm (by omega : m ≤ n),
      show n-m=m+1 by omega]
  have g (e : Cube n × Cube n) (_ : e ∈ edges n m) :
      ExactFlow.correction m (n.choose m) (ExactFlow.counts X) e.1 e.2 ≤ 1 := by
    simp [ExactFlow.correction,ExactFlow.avg,ExactFlow.counts]
  obtain ⟨f,hf⟩ := ExactFlow.shadow_perfect (X:=X) (by omega) (fun a => a.elim) c g
  exact ⟨(Equiv.sumEmpty _ Empty).symm.trans f,fun z => hf (.inl z)⟩

theorem central_of_steps [Fintype A] (hn : n=2*m+1)
    (hq : q+h=m) (hh : 0<h) (ht : ∀ a, τ a < h)
    (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (steps : ∀ u ∈ Ico q m, Step τ rep top u)
    (F : Flexible q τ rep P long)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (CentralPartition π) := by
  obtain ⟨L⟩ := make_band hq hh ht htop hrep steps
  exact assemble hn ht L F π hπ

end Furedi.Inner
