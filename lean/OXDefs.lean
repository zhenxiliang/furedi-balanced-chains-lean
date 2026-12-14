import NCBase

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

/-- An abstract vertex on a saturated outer chain. The chain begins in
rank b i and ends at q. -/
@[ext] structure Site (b : R → ℕ) (q : ℕ) where
  rod : R
  rank : ℕ
  lower : b rod ≤ rank
  upper : rank ≤ q

namespace Site

instance [Fintype R] : Fintype (Site b q) :=
  Fintype.ofInjective (fun x : Site b q => (x.rod,(⟨x.rank,Nat.lt_succ_of_le x.upper⟩ : Fin (q+1))))
    (fun _ _ h => Site.ext (congrArg Prod.fst h) (congrArg (fun z : R × Fin (q+1) => z.2.val) h))

def top (h : ∀ i,b i ≤ q) (i : R) : Site b q := ⟨i,q,h i,le_rfl⟩

@[simp] lemma top_rod (h : ∀ i,b i ≤ q) (i : R) : (top h i).rod = i := rfl
@[simp] lemma top_rank (h : ∀ i,b i ≤ q) (i : R) : (top h i).rank = q := rfl

lemma top_inj (h : ∀ i,b i ≤ q) : Function.Injective (top h) :=
  fun _ _ e => congrArg rod e

def follows (x y : Site b q) : Prop := x.rod = y.rod ∧ x.rank ≤ y.rank

end Site

abbrev Live (b : R → ℕ) (r : ℕ) := {i // b i ≤ r}
abbrev New (b : R → ℕ) (r : ℕ) := {i // b i = r}

/-- The birth ranks prescribe exactly as many slots as each layer has points. -/
structure Inventory (n q : ℕ) (b : R → ℕ) [Fintype R] : Prop where
  mid : q ≤ n/2
  born : ∀ i, b i ≤ q
  count : ∀ r≤q,Fintype.card (Live b r) = n.choose r

end
end Furedi.Outer
