import FTSlots

/-!
# Half volume and the type moment

The number of points required outside the inner band follows from the
counts of types and exchangeable pairs. It is independent of the
locations of the labels and of the chosen ownership of shared vertices.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n m q h : ℕ} {R : Type} {b : R → ℕ}

lemma half_volume (hn : n = 2*m+1) :
    ∑ r ∈ range (m+1), n.choose r = 2^(n-1) := by
  have hs : (∑ r ∈ range (m+1), n.choose (m+1+r)) =
      ∑ r ∈ range (m+1), n.choose r := by
    refine Eq.trans ?_ (sum_range_reflect (Nat.choose n) (m+1))
    apply sum_congr rfl
    intro r hr
    rw [mem_range] at hr
    rw [show m+1-1-r = n-(m+1+r) by omega,Nat.choose_symm (by omega)]
  have he := Nat.sum_range_choose n
  rw [show n+1 = m+1+(m+1) by omega,sum_range_add,hs] at he
  have hp : (2:ℕ)^n = 2^(n-1) * 2 := by
    rw [← pow_succ,show n-1+1 = n by omega]
  omega

lemma rod_volume [Fintype R] (I : Inventory n q b) :
    ∑ i, (q+1-b i) = ∑ r ∈ range (q+1), n.choose r := by
  have ha (i : R) : q+1-b i = ∑ r ∈ range (q+1), if b i ≤ r then 1 else 0 := by
    rw [sum_boole]
    have h : (range (q+1)).filter (fun r => b i ≤ r) = Ico (b i) (q+1) := by
      ext r
      simp [and_comm]
    rw [h,Nat.card_Ico,Nat.cast_id]
  rw [sum_congr rfl (fun i _ => ha i),sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  rw [← I.count r (by omega),sum_boole,Nat.cast_id]
  exact (Fintype.card_subtype (fun i => b i ≤ r)).symm

lemma type_total (hp : 0 < h) (hmid : q+h ≤ n/2) :
    ∑ t ∈ range h, demand n q t = n.choose (q+h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [sum_range_succ]
    by_cases hz : h = 0
    · simp [hz,demand]
    have hb := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=q+h) (by omega)
    rw [ih (by omega) (by omega),demand,if_neg hz,← Nat.add_assoc]
    omega

lemma type_moment (hmid : q+h ≤ n/2) :
    (∑ t ∈ range h, demand n q t * t) + (∑ t ∈ range h, n.choose (q+1+t)) =
      h * n.choose (q+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,sum_range_succ]
    have e := ih (by omega)
    rw [show q+1+h = q+h+1 by omega,← Nat.add_assoc q h 1]
    by_cases hz : h = 0
    · simp [hz]
    rw [demand,if_neg hz]
    have hb := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=q+h) (by omega)
    have he := congrArg (· * h) (Nat.sub_add_cancel hb)
    dsimp only at he
    rw [Nat.add_mul] at he
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_comm (n.choose (q+h)) h,Nat.mul_comm (n.choose (q+h+1)) h] at he
    omega

lemma out_moment [Fintype R] (p : Params n m q h) (I : Inventory n q b) :
    (∑ i, (q+1-b i)) + h*W n = 2^(n-1) + ∑ t ∈ range h, demand n q t * t := by
  have hn := p.odd
  have hq := p.cut
  have hm : q+h = n/2 := by omega
  have he := type_moment (n:=n) (q:=q) (h:=h) hm.le
  rw [hm] at he
  have hs := half_volume hn
  rw [show m+1 = q+1+h by omega,sum_range_add] at hs
  rw [rod_volume I,W]
  omega

end
end Furedi.Outer.Rewire
