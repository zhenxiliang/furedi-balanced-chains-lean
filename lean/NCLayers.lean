import NCFar
import EXShadowBound
import EXFarCost

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
variable {z w : Cube n} {Y : Ω → Cube n → Prop} {d : ℕ → ℝ}

/-- Density of the marked subset. It does not have to agree on different
ranks. When used for sparse endpoints, the rank counts are prescribed. -/
structure Sample (μ : Law Ω) (n : ℕ) where
  bit : Ω → Cube n → Prop
  density : ℕ → ℝ
  cyl : ∀ r, Cylinder μ bit (lev n r) (density r)

def Sample.fn (Y : Sample μ n) := values Y.bit

def Sample.regular (Y : Sample μ n) (u : ℕ) (o : Ω) : Prop :=
  ∀ e∈edges n u, ShadowTests u (Y.fn o) Y.density e.1 e.2

def Sample.far (Y : Sample μ n) (u : ℕ) (S : Finset ℕ) (o : Ω) : Prop :=
  ∀ e∈edges n u, FarTests u S (Y.fn o) Y.density e.1 e.2

def farFee (n : ℕ) := (2:ℝ)^n*n*(3*n^2*farCost n)

lemma Sample.far_budget (Y : Sample μ n) (hu : u<n) {S : Finset ℕ} (hs : ∀ r∈S,r≤u) :
    Budget μ (Y.far u S) (farFee n) := by
  refine (repeated (s:=edges n u) (E:=fun e o =>
    FarTests u S (Y.fn o) Y.density e.1 e.2) (x:=3*n^2*farCost n)
    (fun e he => far_edge hu hs (fun r _ => Y.cyl r) he)).relax ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold farCost;positivity)
  refine (edge_count n u).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
  have top := single_le_sum (f:=n.choose) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_lt hu))
  rw [Nat.sum_range_choose] at top
  exact_mod_cast top

lemma small_fee (hn : 279≤n) :
    (n:ℝ)^3 * (2*farFee n) ≤ 6/5000 := by
  have h := far_volume hn
  unfold farFee farCost
  linarith only [h]

/-- A shadow task specifies an indexing of extra copies by real labels;
the pair of samples records multiplicity one and two. -/
structure ShadowTask (μ : Law Ω) (n u : ℕ) (α : Type) [Fintype α] where
  zone : ShadowZone n u
  X : Ω → α → Cube n
  left : Sample μ n
  right : Sample μ n
  size : n.choose u + Fintype.card α = n.choose (u+1)
  support : ∀ o a, (X o a).card ≤ u
  copies : ∀ o, counts (X o) = left.fn o + right.fn o
  pattern : ∀ o, ShadowPattern u (left.fn o) (right.fn o)

variable [Fintype α]
def ShadowTask.success (T : ShadowTask μ n u α) (o : Ω) : Prop :=
  ∃ f : (↥(lev n u) ⊕ α) ≃ ↥(lev n (u+1)), ∀ a, sources u (T.X o) a ⊆ (f a).val

lemma ShadowTask.good (T : ShadowTask μ n u α) (o : Ω)
    (v : T.left.regular u o) (w : T.right.regular u o) : T.success o :=
  shadow_perfect_of_tests T.zone (T.support o) T.size (T.copies o)
    (unit_values _ _) (unit_values _ _) (T.pattern o) v w

lemma shadow_tasks {S : Finset ℕ} {A : ℕ → Type} [∀ r,Fintype (A r)]
    (task : ∀ u∈S, ShadowTask μ n u (A u)) (hn : 121≤n) :
    Budget μ (fun o => ∀ u, ∀ h:u∈S, (task u h).success o) (68/100) := by
  have side (f : ∀ u, ∀ h:u∈S, Sample μ n) :
      Budget μ (fun o => ∀ u, ∀ h:u∈S, (f u h).regular u o) (34/100) := by
    let P := fun u => if h : u∈S then (f u h).density else fun _ => 0
    let C := fun u => if h : u∈S then (f u h).bit else fun _ _ => False
    refine (shadow_budget (C:=C) (P:=P) hn (S:=S)
      (fun u m => (task u m).zone) ?_).map ?_
    · intro u m r _
      simpa only [P,C,dif_pos m] using (f u m).cyl r
    intro o e u m
    simpa only [Sample.regular,Sample.fn,P,C,dif_pos m] using e u m
  have a := side (fun u m => (task u m).left)
  have b := side (fun u m => (task u m).right)
  rw [show (68:ℝ)/100=34/100+34/100 by norm_num]
  exact (a.pair b).map (fun o e u m => (task u m).good o (e.1 u m) (e.2 u m))

end
end Furedi.Concentration
