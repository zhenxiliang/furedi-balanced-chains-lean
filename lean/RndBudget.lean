import RndGroup

/-! Explicit bounds for the nearly equal shares. A test reveals at most
n^20 vertices. Each step increases its independent colour probability by
at most the factor 1 + n^(-30). -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section
variable {n : ℕ}

def spread (n : ℕ) := 8*(n:ℝ)^30*((n:ℝ)^20+1)
def multiple (n : ℕ) := 1+1/(n:ℝ)^30

theorem multiple_one (n : ℕ) : 1 ≤ multiple n := le_add_of_nonneg_right (by positivity)
theorem multiple_pos (n : ℕ) : 0 < multiple n := zero_lt_one.trans_le (multiple_one n)

theorem spread_gap (hn : 2 ≤ n) :
    0 < spread n - 1 - (n:ℝ)^20 ∧
    spread n + 1 ≤ multiple n * (spread n - 1 - (n:ℝ)^20) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk : 1 ≤ (n:ℝ)^30 := one_le_pow₀ h
  have hl : 1 ≤ (n:ℝ)^20 := one_le_pow₀ h
  have hp : 0 < (n:ℝ)^30 := zero_lt_one.trans_le hk
  have hkL := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n:ℝ)^20 by positivity)
  unfold spread multiple
  constructor
  · nlinarith only [hk,hl,hkL]
  · rw [add_mul,one_mul,one_div,inv_mul_eq_div,←sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith only [hk,hl,hkL]

theorem spread_small (hn : 2 ≤ n) : spread n * n ≤ 2 * (n:ℝ)^100 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : 1 ≤ (n:ℝ) := by linarith
  have hl : 1 ≤ (n:ℝ)^20 := one_le_pow₀ h'
  have hh : (8:ℝ) ≤ (n:ℝ)^49 := by
    refine le_trans ?_ (pow_le_pow_right₀ h' (show 3 ≤ 49 by decide))
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) h _)
  calc
    _ ≤ 8*(n:ℝ)^30*(2*(n:ℝ)^20)*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    _ = 2*(n:ℝ)^51*8 := by ring
    _ ≤ 2*(n:ℝ)^51*(n:ℝ)^49 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem bins_low {N : ℕ} (hn : 2 ≤ n) (hN : 2*n^100 ≤ N) :
    2*(n:ℝ)^100*bins n N ≤ (N:ℝ) := by
  have h : 1 ≤ N/(2*n^100) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hN)
  rw [bins,max_eq_right h]
  exact_mod_cast Nat.mul_div_le N (2*n^100)

theorem bins_high (N : ℕ) (hn : 2 ≤ n) : (N:ℝ) ≤ 4*(n:ℝ)^100*bins n N := by
  have h := Nat.lt_mul_div_succ N (by positivity : 0 < 2*n^100)
  have h' : N/(2*n^100)+1 ≤ 2*bins n N := by
    have h0 := bins_pos n N
    have h1 : N/(2*n^100) ≤ bins n N := le_max_right _ _
    omega
  have hz := h.le.trans (Nat.mul_le_mul_left _ h')
  have hx : N ≤ 4 * n^100 * bins n N := hz.trans_eq (by ring)
  exact_mod_cast hx

theorem spread_bins {N : ℕ} (hn : 2 ≤ n) (hN : 2*n^100 ≤ N) :
    spread n * n * bins n N ≤ (N:ℝ) :=
  (mul_le_mul_of_nonneg_right (spread_small hn) (Nat.cast_nonneg _)).trans (bins_low hn hN)

theorem spread_share {N q : ℕ} (hn : 2 ≤ n) (hq : q ≠ 0 → N ≤ n*q) (j : ℕ) :
    spread n * bins n N * share q (bins n N) j ≤ (spread n+1)*q ∧
    (spread n-1)*q ≤ spread n * bins n N * share q (bins n N) j := by
  by_cases hq' : q = 0
  · simp [hq']
  by_cases hN : 2*n^100 ≤ N
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd : spread n * bins n N ≤ (q:ℝ) := by
      apply le_of_mul_le_mul_left _ hn'
      rw [←mul_assoc,mul_comm _ (spread n)]
      exact (spread_bins hn hN).trans (by exact_mod_cast hq hq')
    obtain ⟨l,r⟩ := share_bounds q (bins n N) j (bins_pos _ _)
    have l' : (bins n N : ℝ) * share q (bins n N) j ≤ (q:ℝ)+ bins n N := by exact_mod_cast l
    have r' : (q:ℝ) ≤ (bins n N : ℝ) * share q (bins n N) j + bins n N := by exact_mod_cast r
    have hp : 0 ≤ spread n := by unfold spread; positivity
    constructor
    · linarith only [hd,mul_le_mul_of_nonneg_left l' hp]
    · linarith only [hd,mul_le_mul_of_nonneg_left r' hp]
  · have eq : bins n N = 1 := by simp [bins,Nat.div_eq_of_lt (not_le.mp hN)]
    rw [eq,share_one,Nat.cast_one,mul_one]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) q]

namespace Scheme
variable {I R X : Type} [Fintype I] [Fintype X] (S : Scheme n I R X)

theorem spread_amount (hn : 2 ≤ n) (g : S.Group) (a : X) :
    spread n * S.num g.1 * S.amount g a ≤ (spread n+1)*S.quota g.1 a ∧
    (spread n-1)*S.quota g.1 a ≤ spread n * S.num g.1 * S.amount g a :=
  spread_share hn (S.low g.1 a) _

theorem spread_size (hn : 2 ≤ n) (g : S.Group) :
    spread n * S.num g.1 * S.size g ≤ (spread n+1)*(layer S.rank g.1).card ∧
    (spread n-1)*(layer S.rank g.1).card ≤ spread n * S.num g.1 * S.size g := by
  have hu := sum_le_sum (s := univ) fun a _ => (S.spread_amount hn g a).1
  have hl := sum_le_sum (s := univ) fun a _ => (S.spread_amount hn g a).2
  simp only [←mul_sum,←Nat.cast_sum,S.total] at hu hl
  exact ⟨hu,hl⟩

theorem size_upper (hn : 2 ≤ n) (g : S.Group) : S.size g ≤ 8*n^100 := by
  let N := (layer S.rank g.1).card
  have hs : 1 ≤ spread n := by linarith [(spread_gap hn).1, pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 20]
  have hd : 0 < (S.num g.1:ℝ) := Nat.cast_pos.mpr (bins_pos _ _)
  suffices h : (S.size g:ℝ) ≤ 8*(n:ℝ)^100 by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (mul_pos (zero_lt_one.trans_le hs) hd)
  calc
    _ ≤ (spread n+1)*N := (S.spread_size hn g).1
    _ ≤ (2*spread n)*N := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (2*spread n)*(4*(n:ℝ)^100*S.num g.1) :=
      mul_le_mul_of_nonneg_left (bins_high N hn) (by positivity)
    _ = _ := by ring

theorem step_bound (hn : 2 ≤ n) (g : S.Group) (a : X)
    (hN : 2*n^100 ≤ (layer S.rank g.1).card) :
    0 < (S.size g:ℝ) - (n:ℝ)^20 ∧
    (S.amount g a:ℝ) ≤ (multiple n * ((S.quota g.1 a:ℝ)/(layer S.rank g.1).card)) *
      ((S.size g:ℝ) - (n:ℝ)^20) := by
  let N := (layer S.rank g.1).card
  let L := (n:ℝ)^20
  let H := spread n - 1 - L
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (S.pos _)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hs : 0 < spread n := by unfold spread; positivity
  have hd : 0 < (S.num g.1:ℝ) := Nat.cast_pos.mpr (bins_pos _ _)
  have hm := multiple_pos n
  obtain ⟨hh,hk⟩ := spread_gap hn
  have hdN : spread n * S.num g.1 ≤ (N:ℝ) := by
    refine le_trans ?_ (spread_bins hn hN)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hs.le hn') hd.le
  have hl : H*N ≤ spread n * S.num g.1 * ((S.size g:ℝ)-L) := by
    have hsize : (spread n-1)*N ≤ spread n * S.num g.1 * S.size g := (S.spread_size hn g).2
    dsimp only [H]
    linarith only [hsize,mul_le_mul_of_nonneg_right hdN (show 0 ≤ L by unfold L; positivity)]
  constructor
  · exact pos_of_mul_pos_right ((mul_pos hh hp).trans_le hl) (mul_nonneg hs.le hd.le)
  · apply le_of_mul_le_mul_left _ (mul_pos hs hd)
    calc
      _ ≤ (spread n+1)*S.quota g.1 a := (S.spread_amount hn g a).1
      _ ≤ (multiple n * H)*S.quota g.1 a := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (multiple n * ((S.quota g.1 a:ℝ)/N)) * (H*N) := by field_simp; ring
      _ ≤ (multiple n * ((S.quota g.1 a:ℝ)/N)) * (spread n * S.num g.1 * ((S.size g:ℝ)-L)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by dsimp only [N,L]; ring

end Scheme
end
end Furedi.Rnd
