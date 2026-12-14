import NCLayers

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
variable {z w : Cube n} {Y : Ω → Cube n → Prop} {d : ℕ → ℝ}

variable {β : Type} [Fintype α] [Fintype β] {U : Finset ℕ}

structure EndSample (μ : Law Ω) (n u : ℕ) (α : Type) [Fintype α]
    (X : Ω → α → Cube n) (price : ℝ) where
  Y : Sample μ n
  ranks : Finset ℕ
  le : ∀ r∈ranks, r≤u
  support : ∀ o a, (X o a).card ≤ u
  eq : ∀ o, counts (X o) = Y.fn o
  cost : ∀ o, Y.far u ranks o → OneSide u (Fintype.card α) (counts (X o)) price

def EndSample.single (Y : Sample μ n) (X : Ω → α → Cube n)
    (hu : u<n) (hr : r≤u) (hx : ∀ o a, (X o a).card = r)
    (hB : 0 < Fintype.card α) (eq : ∀ o, counts (X o) = Y.fn o)
    (p : ∀ o, avg (lev n r) (Y.fn o) = Y.density r) :
    EndSample μ n u α X (sideCost n u r (Fintype.card α)) where
  Y := Y
  ranks := {r}
  le := by simpa
  support o a := (hx o a).trans_le hr
  eq := eq
  cost o v := by
    apply oneSide_single (p:=Y.density) hu hr (hx o) hB
    · rw [eq];exact p o
    rw [eq]
    exact v

structure FarTask (μ : Law Ω) (n : ℕ) (α β : Type) [Fintype α] [Fintype β] where
  X : Ω → α → Cube n
  Y : Ω → β → Cube n
  height : ℕ
  lt : height<n
  price : ℝ
  coPrice : ℝ
  cap : price + coPrice ≤ 1
  size : Fintype.card α = Fintype.card β
  low : EndSample μ n height α X price
  high : EndSample μ n (n-(height+1)) β (fun o b => (Y o b)ᶜ) coPrice

def FarTask.success (T : FarTask μ n α β) (o : Ω) : Prop :=
  ∃ f : α ≃ β, ∀ a, T.X o a ⊆ T.Y o (f a)

lemma FarTask.budget (T : FarTask μ n α β) :
    Budget μ T.success (2*farFee n) := by
  have lt := T.lt
  rw [two_mul]
  refine ((T.low.Y.far_budget T.lt T.low.le).pair
    (T.high.Y.far_budget (show n-(T.height+1)<n by omega) T.high.le)).map ?_
  intro o e
  refine far_perfect_of_bounds T.lt (T.low.support o) ?_ T.size _ _
    (T.low.cost o e.1) (T.high.cost o e.2) T.cap
  intro b
  have a := T.high.support o b
  rw [cube_compl_card] at a
  omega

lemma far_tasks {ι : Type} {I : Finset ι} {A B : ι → Type} [∀ i,Fintype (A i)]
    [∀ i,Fintype (B i)] (task : ∀ i:ι, FarTask μ n (A i) (B i))
    (hn : I.Nonempty → 279≤n) (hc : I.card ≤ n^3) :
    Budget μ (fun o => ∀ i∈I, (task i).success o) (6/5000) := by
  rcases I.eq_empty_or_nonempty with e|e
  · subst I; exact Budget.pure (by simp) (by norm_num)
  refine (repeated (s:=I) (E:=fun i => (task i).success) (x:=2*farFee n)
    (fun i _ => (task i).budget)).relax ?_
  refine (mul_le_mul_of_nonneg_right ?_ (show 0≤2*farFee n by unfold farFee farCost;positivity)).trans
    (small_fee (hn e))
  exact_mod_cast hc

/-- All matching problems are solved on one common outcome.
No independence between the problems is used. -/
theorem simultaneous {ι : Type} {S : Finset ℕ} {I : Finset ι}
    {L : ℕ → Type} [∀ r,Fintype (L r)]
    {A B : ι → Type} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    (inner : ∀ u∈S, ShadowTask μ n u (L u))
    (outer : ∀ i:ι, FarTask μ n (A i) (B i))
    (hn : 121≤n) (hg : I.Nonempty → 279≤n) (hc : I.card ≤ n^3) :
    ∃ o, (∀ u,∀ h:u∈S, (inner u h).success o) ∧ (∀ i∈I, (outer i).success o) :=
  ((shadow_tasks inner hn).pair (far_tasks outer hg hc)).obtain (by norm_num)

end
end Furedi.Concentration
