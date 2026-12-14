import RWDefs

/-! One-run segments and the empty lists of matching tasks. -/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J A ι : Type} {b : R → ℕ} {q : ℕ}

def Run.blank (s : Run b q) : Run b q :=
  ⟨s.rod,0,0,Nat.zero_le _⟩

def Groups.none {active : J → Prop} {key : J → ℕ × ℕ} (h : ∀ j, ¬active j) :
    Groups J Empty (fun _ => Empty) active key where
  embed := Function.Embedding.ofIsEmpty
  cover j := by
    constructor
    · rintro ⟨⟨g,_⟩,_⟩
      exact g.elim
    exact fun hj => (h j hj).elim
  aligned g := g.elim

namespace Cuts

variable (s : J → Run b q) {tag : J → Token ι A} {τ : A → ℕ}
    {rep : A → Site b q} {P : Inner.Pairs ι A} {long : Bool}

def simple : Cuts b q J :=
  ⟨s,fun j => (s j).blank,fun j => (s j).blank,fun _ _ => rfl⟩

@[simp] lemma simple_len (j : J) : (simple s).len j = (s j).len := rfl

@[simp] lemma simple_first (j : J) (h : 0 < (s j).len) :
    (simple s).first j h = (s j).first h :=
  dif_pos h

lemma simple_valid
    (valid : ∀ j, (tag j).Valid P) (labels : ∀ a, ∃! j, (tag j).Uses P a)
    (lengths : ∀ j, (s j).len = (tag j).len τ P long)
    (marks : ∀ j a, (tag j).Uses P a → ∀ h : 0 < (s j).len, rep a = (s j).first h) :
    (simple s).Valid tag τ rep P long :=
  ⟨valid,labels,lengths,fun j a ha h => (marks j a ha h).trans (simple_first s j h).symm⟩

variable [Fintype J] [Fintype R]

lemma simple_packed
    (separate : ∀ j k, (s j).rod = (s k).rod →
      ∀ d, (s j).Contains d → (s k).Contains d → j = k)
    (volume : ∑ j, (s j).len = ∑ i, (q + 1 - b i)) : (simple s).Packed := by
  refine ⟨?_,volume⟩
  intro j k u v he d hu hv
  cases u <;> cases v <;>
    simp only [simple,run,Run.blank,Run.Contains,Nat.add_zero,Nat.not_lt_zero,and_false] at *
  exact ⟨separate j k he d hu hv,trivial⟩

def simpleWiring (packed : (simple s).Packed) :
    Wiring (simple s) Empty (fun _ => Empty) Empty (fun _ => Empty) :=
  ⟨packed,Groups.none (fun _ => Nat.lt_irrefl 0),
    Groups.none (fun _ h => Nat.lt_irrefl 0 h.2)⟩

end Cuts
end
end Furedi.Outer.Rewire
