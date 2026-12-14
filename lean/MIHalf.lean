import MIWidths

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
open Rewire
variable {L U a b j t : ℕ} {I J : Band}

lemma mass_half (odd : n = 2*m+1) :
    ∑ i ∈ range (m+1), n.choose (m-i) = 2^(n-1) := by
  have a : ∑ i∈range (m+1),n.choose (m+1+i) =
      ∑ i∈range (m+1),n.choose (m-i) := by
    apply sum_congr rfl
    intro i h
    rw [mem_range] at h
    rw [←Nat.choose_symm (show m+1+i≤n by omega),show n-(m+1+i)=m-i by omega]
  have f := Nat.sum_range_choose n
  rw [show n+1=(m+1)+(m+1) by omega,sum_range_add,a] at f
  have g := sum_range_reflect n.choose (m+1)
  rw [Nat.add_sub_cancel] at g
  have z : 2^n = 2^(n-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1≤n by omega)]
  omega

lemma tail_part (odd : n=2*m+1) (le : k+t≤m) :
    (2*k+2) * (∑ j∈range t,n.choose (m-(k+1+j))) + (m-k)*n.choose (m-(k+t)) ≤
      (m-k)*n.choose (m-k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : k+t<m := by omega
    have a := middle_step odd ht
    have y : m+1+(k+t+1) = (m+k+2)+t := by omega
    have z : m-(k+t)+t=m-k := by omega
    have u : (m+k+2)*n.choose (m-(k+t+1)) ≤ (m-k)*n.choose (m-(k+t)) := by
      rw [y] at a
      calc
        _ ≤ n.choose (m-(k+t+1)) * (m+k+2+t) :=
          (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (by omega))
        _ = _ := a
        _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (show m-(k+t)≤m-k by omega)) (Nat.mul_comm _ _).le
    rw [sum_range_succ,show k+1+t=k+t+1 by omega,show k+t.succ=k+t+1 by omega]
    have b : (2*k+2)+(m-k) = m+k+2 := by omega
    rw [← b,add_mul] at u
    linarith only [u,ih ht.le]

lemma tail_rest (odd : n=2*m+1) (le : k≤m) :
    (2*k+2) * (∑ j∈range (m-k),n.choose (m-(k+1+j))) ≤
      (m-k)*n.choose (m-k) :=
  le_trans (Nat.le_add_right _ _) (tail_part odd (by omega))

lemma half_split (odd : n=2*m+1) (le : k≤m) :
    (∑ i∈range (k+1),n.choose (m-i)) +
    (∑ j∈range (m-k),n.choose (m-(k+1+j))) = 2^(n-1) := by
  have a := mass_half odd
  rwa [show m+1=k+1+(m-k) by omega,sum_range_add] at a

end Middle

end
end Furedi.Outer.Design
