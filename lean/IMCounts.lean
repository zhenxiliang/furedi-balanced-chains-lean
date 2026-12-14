import IMModel

/-! Bounds for the translated walk, supplemental labels and their switch pool. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}
variable {A : Model h long}
namespace Context
variable (E : Context n m q h X L U long A)
include E

lemma trailing (hi : i ≤ 3*h) : (A.R (h+i)).Holds n (Design.trailing n q i) := by
  have a := E.sizing.cut
  have b := E.wide
  rw [Design.trailing,if_pos (by omega)]
  have c := E.box.width (h+i) (by omega)
  rwa [show m-(h+i)=q-i by omega] at c

lemma pair_le (t : ℕ) : pairBefore n q h X t ≤ mainBefore n q h t := by
  rw [← E.base.pair_sum,← E.base.picked_sum]
  exact sum_le_sum (fun _ _ => E.base.pair_le _)

lemma blend_prefix (i j : ℕ) :
    |((pairBefore n q h X i + (mainBefore n q h j - pairBefore n q h X j):ℕ):ℝ) -
      blend (share n q X) (mainBefore n q h i) (mainBefore n q h j)| ≤ 1 := by
  obtain ⟨a,b⟩ := E.base.pair_before_error i
  obtain ⟨c,d⟩ := E.base.pair_before_error j
  rw [Nat.cast_add,Nat.cast_sub (E.pair_le _),blend,abs_le]
  constructor <;> linarith only [a,b,c,d]

lemma walk_nat (hi : 0 < i) :
    translated n q h X long i =
      W n - n.choose (q-1) + Design.trailing n q i +
        (pairBefore n q h X i +
          (mainBefore n q h (i+1-2*long.toNat) - pairBefore n q h X (i+1-2*long.toNat))) := by
  have a := E.pair_le (i+1-2*long.toNat)
  have b : n.choose (q-1) ≤ W n := Nat.choose_le_middle _ _
  rw [translated,E.base.psi_formula hi]
  omega

lemma walk (hi : i ≤ 3*h) : (A.walk i).Holds n (translated n q h X long i) := by
  rw [Model.walk]
  split
  · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simpa only [translated,E.base.psi_zero,zero_add,Int.toNat_natCast] using Band.whole n
    simpa only [translated,E.base.psi_one,zero_add,Int.toNat_natCast] using Band.whole n
  split
  · rename_i k
    have e : translated n q h X long i = W n + Design.trailing n q i := by
      rw [translated,E.base.psi_end k]
      omega
    rw [e]
    exact (Band.whole n).add (E.trailing hi)
  rw [E.walk_nat (by omega)]
  exact (((Band.whole n).sub E.pool).add (E.trailing hi)).add
    ((E.lambda.mix_real (E.cumul _) (E.cumul _)).approx E.room (by rw [Nat.cast_one];exact E.blend_prefix _ _))

lemma aux (ht : t<h) : (A.aux t).Holds n (auxCount n q h X long t) := by
  rw [Model.aux]
  split
  · rename_i e
    subst t
    rw [E.base.surplus_zero]
    have a := E.box.step h (by omega)
    rw [layerGap,show m+1-h=q+1 by have := E.sizing.cut;omega,
      show m-h=q by have := E.sizing.cut;omega] at a
    exact a.sub E.firstPairs
  rw [E.base.surplus_formula (by omega) ht]
  have w := E.box.width (h-t) (by omega)
  rw [show m-(h-t)=q+t by have := E.sizing.cut;omega] at w
  apply ((E.kind ht).least (((Band.whole n).sub w).sub E.pool)).sub
  split
  · exact E.firstUse
  exact Band.zero n

lemma want : A.want.Holds n (2*extraPairs n q X) := by
  have w := E.box.width h (by omega)
  rw [show m-h=q by have := E.sizing.cut;omega] at w
  exact (E.exchange.sub w).times 2

lemma left (ht : t≤h) :
    (A.left t).Holds n (2*extraPairs n q X - ∑ j ∈ range t, auxCount n q h X long j) :=
  E.want.sub (Band.total_holds fun _ hj => E.aux (hj.trans_le ht))

lemma taken (ht : t<h) : (A.taken t).Holds n (inPairs n q h X long t) :=
  (E.aux ht).least (E.left ht.le)

lemma fixed (ht : t<h) : (A.fixed t).Holds n (singles n q h X long t) :=
  (E.aux ht).sub (E.taken ht)

lemma fixedAt (i : ℕ) : (A.fixedAt i).Holds n (Design.fixedAt n q h X long i) := by
  rw [Model.fixedAt,Design.fixedAt]
  by_cases e : long.toNat ≤ i
  · have k (t) : t+long.toNat=i ↔ t=i-long.toNat := by omega
    simp_rw [k,sum_ite_eq',mem_range,and_iff_right e]
    split
    · exact E.fixed (by assumption)
    exact Band.zero n
  rw [if_neg (by omega),sum_eq_zero (fun t _ => by rw [if_neg (by omega)])]
  exact Band.zero n

lemma pairedAt (i : ℕ) : (A.pairedAt i).Holds n (chosenAt n q h X long i) := by
  rw [Model.pairedAt,chosenAt]
  by_cases e : i%2=1
  · have k (t) : 2*t+1=i ↔ t=i/2 := by omega
    simp_rw [k,sum_ite_eq',mem_range,and_iff_right e]
    split
    · exact E.taken (by assumption)
    exact Band.zero n
  rw [if_neg (by omega),sum_eq_zero (fun t _ => by rw [if_neg (by omega)])]
  exact Band.zero n

end Context

end Furedi.Outer.Design.Middle
