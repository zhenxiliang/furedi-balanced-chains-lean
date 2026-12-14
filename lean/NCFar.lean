import NCShadow

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
variable {z w : Cube n} {Y : Ω → Cube n → Prop} {d : ℕ → ℝ}

def VertexTest (n r : ℕ) (z : Cube n) (m : Cube n → ℝ) (p : ℝ) : Prop :=
  p - farRad n p (z.powersetCard r).card ≤ avg (z.powersetCard r) m

def PairTest (n r i : ℕ) (z w : Cube n) (m : Cube n → ℝ) (p : ℝ) : Prop :=
  avg (testA r i z w) m ≤ p + (farRad n p (testA r i z w).card +
    farBias n (testA r i z w).card) ∧
    p - farRad n p (testB r i z w).card ≤ avg (testB r i z w) m

lemma vertex (hn : 0<n) (c : Cylinder μ Y (lev n r) p) (hr : r≤z.card) :
    Budget μ (fun o => VertexTest n r z (values Y o) p) (farCost n) := by
  have a : z.powersetCard r ⊆ lev n r :=
    fun _ h => in_lev.mpr (mem_powersetCard.mp h).2
  have b : (z.powersetCard r).Nonempty := by
    rw [← card_pos,card_powersetCard];exact Nat.choose_pos hr
  exact le_trans (μ.prob_le fun _ m => lt_of_not_ge m) (c.far a b hn).2

lemma far_pair (hn : 0<n) (c : Cylinder μ Y (lev n r) p) (he : (z,w)∈edges n u)
    (hi : i < min r (n-(u+1))) (hr : r ≤ u) :
    Budget μ (fun o => PairTest n r i z w (values Y o) p) (2*farCost n) := by
  obtain ⟨a,b⟩ := test_nonempty he hi hr
  rw [two_mul]
  unfold PairTest
  refine Budget.pair ?_ ?_
  · rw [←add_assoc]
    exact le_trans (μ.prob_le fun _ m => lt_of_not_ge m)
      (c.far (testA_subset r i z w) a hn).1
  exact le_trans (μ.prob_le fun _ m => lt_of_not_ge m)
      (c.far (testB_subset r i z w) b hn).2

variable {S : Finset ℕ}
lemma far_edge (hu : u<n) (hs : ∀ r∈S,r≤u) (c : ∀ r∈S, Cylinder μ Y (lev n r) (d r))
    (he : (z,w)∈edges n u) :
    Budget μ (fun o => FarTests u S (values Y o) d z w) (3*n^2*farCost n) := by
  have hn : 0<n := by omega
  have hz : z.card = u := (in_edges.mp he).1
  have le : (S.card:ℝ) ≤ n := by
    exact_mod_cast show S.card≤n by
      have v := card_le_card (show S⊆range n from fun r m => mem_range.mpr ((hs r m).trans_lt hu))
      rwa [card_range] at v
  have v := repeated (s:=S) (E:=fun r o => VertexTest n r z (values Y o) (d r))
    (x:=farCost n) (fun r m => vertex hn (c r m) ((hs r m).trans_eq hz.symm))
  let E := fun r i o => PairTest n r i z w (values Y o) (d r)
  have e (r : ℕ) (m : r∈S) :
      Budget μ (fun o => ∀ i ∈ range (min r (n-(u+1))), E r i o) ((n:ℝ)*(2*farCost n)) := by
    refine (repeated (E:=E r) (s:=range (min r (n-(u+1)))) (x:=2*farCost n)
      (fun i mi => far_pair hn (c r m) he (mem_range.mp mi) (hs r m))).relax ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold farCost;positivity)
    rw [card_range]
    exact_mod_cast show min r (n-(u+1)) ≤ n by omega
  refine (v.pair (repeated (E:=fun r o =>
    ∀ i ∈ range (min r (n-(u+1))), E r i o) e)).map
    (fun _ h => ⟨h.1,fun r m i hi => h.2 r m i (mem_range.mpr hi)⟩) |>.relax ?_
  have a : (1:ℝ)≤n := by exact_mod_cast hn
  have hn2 : (n:ℝ)≤(n:ℝ)^2 := by nlinarith
  have t : S.card+2*S.card*(n:ℝ) ≤ 3*(n:ℝ)^2 := by nlinarith only [le,hn2,mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n)]
  linarith only [mul_le_mul_of_nonneg_right t (show 0≤farCost n from (exp_pos _).le)]

end
end Furedi.Concentration
