import NCEdge

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
variable {z w : Cube n} {Y : Ω → Cube n → Prop} {d : ℕ → ℝ}

def Regular (r i : ℕ) (z w : Cube n) (m : Cube n → ℝ) (p : ℝ) : Prop :=
  avg (testA r i z w) m ≤ p + shadowRad n (testA r i z w).card ∧
    p - shadowRad n (testB r i z w).card ≤ avg (testB r i z w) m

def halfCost (n : ℕ) := (n:ℝ)^2/2*baseCost n + rareCost n

lemma single_edge (h : ShadowZone n u) (c : ∀ r≤u, Cylinder μ Y (lev n r) (d r))
    (he : (z,w)∈edges n u) :
    Budget μ (fun o => ShadowTests u (values Y o) d z w) (halfCost n) := by
  have hn := h.dim
  have hu := h.mid
  let E := fun r i o => Regular r i z w (values Y o) (d r)
  have good (r : ℕ) (hr : r∈range (u+1)) :
      Budget μ (fun o => ∀ i ∈ range (min r (n-(u+1))), E r i o) ((u+1:ℕ)*(2*baseCost n)) := by
    rw [mem_range] at hr
    refine (repeated (E:=E r) (s:=range (min r (n-(u+1)))) (x:=2*baseCost n)
      (fun i mi => regular (by omega) (c r (by omega)) he (mem_range.mp mi) (by omega))).relax ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold baseCost; positivity)
    rw [card_range]
    exact_mod_cast show min r (n-(u+1)) ≤ u+1 by omega
  have reg : Budget μ (fun o => ∀ r∈range (u+1),∀ i∈range (min r (n-(u+1))),E r i o)
      ((n:ℝ)^2/2 * baseCost n) := by
    refine (repeated (s:=range (u+1)) (E:=fun r o =>
      ∀ i ∈ range (min r (n-(u+1))), E r i o) good).relax ?_
    rw [card_range]
    have v : (2:ℝ)*((u+1:ℕ):ℝ) ≤ n := by exact_mod_cast show 2*(u+1)≤n by omega
    have g : 2*((u+1:ℕ):ℝ)^2 ≤ (n:ℝ)^2/2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) v 2]
    linarith only [mul_le_mul_of_nonneg_right g (show 0≤baseCost n from (exp_pos _).le)]
  apply (reg.pair (exceptional h (c u le_rfl) he)).map
  intro o a r hr i hi
  split
  · next e =>
    rcases e with ⟨rfl,rfl⟩
    exact a.2
  exact a.1 r (mem_range.mpr (Nat.lt_succ_of_le hr)) i (mem_range.mpr hi)

lemma shadow_budget {S : Finset ℕ} {C : ℕ → Ω → Cube n → Prop} {P : ℕ → ℕ → ℝ}
    (hn : 121≤n) (hs : ∀ u∈S, ShadowZone n u)
    (c : ∀ u∈S, ∀ r≤u, Cylinder μ (C u) (lev n r) (P u r)) :
    Budget μ (fun o => ∀ u∈S,∀ e∈edges n u,
      ShadowTests u (values (C u) o) (P u) e.1 e.2) (34/100) := by
  have lt (u) (m : u∈S) : u<n := by have := (hs u m).mid;omega
  refine (all_edges (E:=fun u z w o => ShadowTests u (values (C u) o) (P u) z w)
    lt (show 0≤halfCost n by unfold halfCost baseCost rareCost;positivity)
    (fun u m e he => single_edge (hs u m) (c u m) he)).relax ?_
  obtain ⟨a,b⟩ := shadow_volume hn
  unfold halfCost baseCost rareCost
  linarith only [a,b]

end
end Furedi.Concentration
