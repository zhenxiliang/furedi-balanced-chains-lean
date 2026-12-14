import RndExact
import FAssign

/-! The reference law on the Boolean lattice and the footprints of all
rooted tests. A missing colour index denotes the entire layer. -/
namespace Furedi.Rnd
open Finset TestRounding BooleanExtensions
open scoped Classical
noncomputable section

variable {n k j : ℕ} {a : ℕ → ℕ → ℕ}

/-- An elementary fixed-order binomial lower bound suffices on the
whole interval in which the schedule permits splitting. -/
theorem layer_wide (hn : U.Big n) (h : n ≤ 3*j) (h' : 3*j ≤ 2*n) :
    2*n^100 ≤ n.choose j := by
  have nn := hn.nat
  refine le_trans ?_ (Route.choose_middle (a := 120) (by omega) (by omega))
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos 120)
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
  apply le_of_mul_le_mul_left _ (show 0 < 2^120 by positivity)
  have hq : 2^120 * Nat.factorial 120 * 2 ≤ n^20 :=
    le_trans (by decide +kernel : 2^120 * Nat.factorial 120 * 2 ≤ (10^60)^20)
      (Nat.pow_le_pow_left nn _)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←mul_pow]
  refine (Nat.mul_le_mul_right _ hq).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_left (by omega) 120

theorem column_bound [Target] (lo : k*M n ≤ 2^n) : k ≤ n+1 := by
  apply le_of_mul_le_mul_right _ (M_pos n)
  change k * M n ≤ (n+1)*M n
  refine lo.trans ?_
  rw [←Nat.sum_range_choose]
  have h := sum_le_card_nsmul (range (n+1)) n.choose (M n) (fun i _ => (Nat.choose_le_middle i n).trans (M_lower n))
  rwa [card_range,smul_eq_mul] at h

def degree (x : Cube n) : Fin (n+1) :=
  ⟨x.card,Nat.lt_succ_of_le (by simpa using card_le_univ x)⟩

@[simp] theorem degree_val (x : Cube n) : (degree x).val = x.card := rfl

@[simp] theorem layer_degree (r : Fin (n+1)) : layer degree r = lev n r.val := by
  ext x
  simp [Fin.ext_iff]

def cubeScheme (hn : U.Big n) (D : Layout n k a) :
    Scheme n (Cube n) (Fin (n+1)) (Fin (k+1)) where
  rank := degree
  quota r d := a r d
  pos r := by rw [layer_degree,lev_card]; exact Nat.choose_pos (Nat.le_of_lt_succ r.isLt)
  total r := by
    rw [layer_degree,lev_card,Fin.sum_univ_eq_sum_range (a r.val)]
    exact D.row _ (Nat.le_of_lt_succ r.isLt)
  low r d hd := by
    rw [layer_degree,lev_card]
    have ha := D.dense _ (Nat.le_of_lt_succ r.isLt) _ (Nat.le_of_lt_succ d.isLt)
      (Nat.pos_of_ne_zero hd)
    have hb : 1 ≤ eta n * n := le_trans (by norm_num) hn.en
    have hc : (n.choose r.val:ℝ) ≤ (n:ℝ) * a r.val d.val := calc
      _ ≤ (eta n * n) * n.choose r.val := le_mul_of_one_le_left (by positivity) hb
      _ = n * (eta n * n.choose r.val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
    exact_mod_cast hc
  small r h d hd := by
    rw [layer_degree,lev_card] at h ⊢
    have out : 3*r.val < n ∨ 2*n < 3*r.val := by
      by_contra bad
      push_neg at bad
      exact (not_le.mpr h) (layer_wide hn bad.1 bad.2)
    exact D.outside _ (Nat.le_of_lt_succ r.isLt) out _ (Nat.le_of_lt_succ d.isLt)
      (Nat.pos_of_ne_zero hd)

abbrev Tint (k : ℕ) := Option (Fin (k+1))
abbrev Test (n k : ℕ) := Cube n × Fin n × Tint k × Tint k

def footprint (u : Test n k) : Finset (Cube n) := ball u.1 7

def watches (k : ℕ) (x : Cube n) : Finset (Test n k) := ball x 7 ×ˢ univ

theorem covered (u : Test n k) (x : Cube n) (h : x ∈ footprint u) : u ∈ watches k x :=
  mem_product.mpr ⟨ball_symm h,mem_univ _⟩

theorem footprint_card (hn : U.Big n) (u : Test n k) : (footprint u).card ≤ n^20 := by
  have nn := hn.nat
  exact (ball_card u.1 7 (by omega)).trans (Nat.pow_le_pow_right (by omega) (by decide))

theorem watches_card (hn : U.Big n) (hk : k ≤ n+1) (x : Cube n) :
    (watches k x).card ≤ n^30 := by
  have nn := hn.nat
  have h : k+1+1 ≤ n^2 := by
    have h2 : 2 ≤ n := by omega
    have h3 : n+3 ≤ n*2 := by omega
    exact (by omega : k+1+1 ≤ n+3).trans (h3.trans
      (by rw [sq]; exact Nat.mul_le_mul_left _ h2))
  rw [watches,card_product,card_univ]
  simp only [Tint,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  refine (Nat.mul_le_mul (ball_card x 7 (by omega)) (Nat.mul_le_mul_left n
    (Nat.mul_le_mul h h))).trans ?_
  calc
    _ = n^13 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end
end Furedi.Rnd
