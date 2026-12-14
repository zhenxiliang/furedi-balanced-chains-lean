import RWJobPrefix

/-!
# Supply prefixes after separating the reserves

The regular matrix is ordered by (original length, target length).
A rare donor contributes only its part deeper than the dedicated pin,
so its effective key is (K₀,J+d).
-/
namespace Furedi.Outer.Design.Flow.Data
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    (D : F.Data)

private def piece (x : Position) (i l p : ℕ) :=
  if pos i (min i l+p) < x then i - (min i l+p) else 0

private lemma ordinary (x : Position) (i l : ℕ) :
    piece x i l 0 = if pos i l < x then i-l else 0 := by
  by_cases h : l ≤ i
  · simp [piece,min_eq_right h]
  simp [piece,min_eq_left (le_of_not_ge h),Nat.sub_eq_zero_of_le (le_of_not_ge h)]

private lemma receiver (x : Position) (i d : ℕ) : piece x i (i+d) 0 = 0 := by
  simp [piece,min_eq_left (Nat.le_add_right _ _)]

private lemma donor (G : Y.Good q) (x : Position) (d : ℕ) :
    Y.donors n A.additions d *
        piece x (Y.donorLength n A.additions d) Y.J (Y.pin A d) =
      if pos Y.K₀ (Y.J+d) < x then Y.rare A d * (Y.K₀-(Y.J+d)) else 0 := by
  have he := Reserve.pin_fits G A d
  rw [piece,min_eq_right (show Y.J ≤ Y.donorLength n A.additions d by omega)]
  by_cases hp : Y.periodic n A.additions d <;>
    simp [Reserve.donors,Reserve.donorLength,Reserve.rare,Reserve.pin,hp,mul_ite]

lemma stock_prior (x : Position) : D.stock.prior x = F.supplyVol x := by
  rw [Queue.prior,sum_filter,Fintype.sum_prod_type]
  simp only [stock,strip_qty,D.size,one_mul,Fintype.sum_bool]
  have hr (i : F.Rod) :
      (if F.stockPhase (i,true) = 0 ∧ F.key (i,true) < x then F.size (i,true) else 0) +
      (if F.stockPhase (i,false) = 0 ∧ F.key (i,false) < x then F.size (i,false) else 0) =
      piece x (F.orig i) (F.goal i) (F.pin i) := by
    have h : F.give i = 0 → F.pin i = 0 := by
      rcases i with i|(t|t)
      · exact fun _ => rfl
      · exact fun _ => rfl
      exact fun e => (Nat.ne_of_gt (show 0 < t.1.val from (mem_Icc.mp t.1.property).1) e).elim
    have hzero : (if F.stockPhase (i,false) = 0 ∧ F.key (i,false) < x then F.size (i,false) else 0) = 0 := by
      split
      next he => exact h he.1
      rfl
    rw [hzero,add_zero]
    simp only [stockPhase,if_true,true_and,Flow.size,Flow.key,Flow.start,Flow.depth,piece]
  rw [sum_congr rfl (fun i _ => hr i),F.sum_rods (fun i l p _ _ => piece x i l p)]
  simp only [receiver,mul_zero,sum_const_zero,zero_add]
  simp only [ordinary,mul_ite]
  rw [sum_congr (s₁ := Y.lengths) rfl (fun d _ => donor (A := A) D.good x d)]
  simp only [supplyVol,Flow.high,Reserve.special,mul_zero]

lemma stock_upto (i l : ℕ) : D.stock.upto (pos i l) = F.supplyVol (pos i (l+1)) := by
  rw [← D.stock_prior,Queue.upto,Queue.prior]
  have he (y : Position) : y ≤ pos i l ↔ y < pos i (l+1) := by
    simp only [pos,Prod.Lex.le_iff,Prod.Lex.lt_iff,ofLex_toLex,Nat.lt_succ_iff]
  simp only [he]

end
end Furedi.Outer.Design.Flow.Data
