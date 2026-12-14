import FTRods

/-!
# The omitted lower ends of the rods

Short fixed jobs consume one cell in short mode. In long mode, fixed
jobs of types one and two consume two and three cells respectively.
The exceptional shortening ensures that no remainder has length one.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {K d H : ℕ}

def loose (K : ℕ) (long : Bool) (i : Rod n q) :=
  q+1-birth n q i - retained K long i

def ones (long : Bool) (D : ℕ) := if long then (D-3*(D%2))/2 else D
def twos (long : Bool) (D : ℕ) := if long then D%2 else 0

def filler (long : Bool) (D : ℕ) : List Tile :=
  List.replicate (ones long D) (.one 1) ++ List.replicate (twos long D) (.one 2)

lemma loose_formula (h0 : 2 ≤ K) (hK : K+2 ≤ q) (long : Bool) (i : Rod n q) :
    loose K long i = q-K+1-birth n q i +
      if long then (if birth n q i = q-K then 1 else 0) else 0 := by
  unfold loose retained keep
  cases long <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,
    if_true,if_false,beq_iff_eq] <;> split_ifs <;> omega

lemma no_single (h0 : 2 ≤ K) (hK : K+2 ≤ q) (i : Rod n q) : loose K true i ≠ 1 := by
  rw [loose_formula h0 hK,if_pos rfl]
  split <;> omega

lemma long_count {D : ℕ} (h : D ≠ 1) : 2*ones true D + 3*twos true D = D := by
  simp only [ones,twos,if_true]
  omega

lemma filler_extent (h0 : 2 ≤ K) (hK : K+2 ≤ q) (long : Bool) (i : Rod n q) :
    ((filler long (loose K long i)).map (Tile.len long)).sum = loose K long i := by
  simp only [filler,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,smul_eq_mul]
  cases long with
  | false => simp [ones,twos,Tile.len]
  | true =>
    change ones true (loose K true i) * 2 + twos true (loose K true i) * 3 = _
    rw [mul_comm _ 2,mul_comm _ 3,long_count (no_single h0 hK i)]

lemma filler_good (hh : 3 ≤ h) (long style : Bool) (D : ℕ) :
    (filler long D).all (Pattern.goodLater h long style) := by
  rw [List.all_eq_true]
  intro w hw
  have a : 1 < h := by omega
  have b : 2 < h := by omega
  have c : 0 < h := by omega
  simp only [filler,List.mem_append,List.mem_replicate] at hw
  rcases hw with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases long <;>
    simp [Pattern.goodLater,Tile.fits,Tile.left,Tile.right,Tile.paired,Tile.len,a,b,c]

lemma filler_hits (long : Bool) (D t : ℕ) :
    ((filler long D).map (Tile.hits t)).sum =
      (if t=1 then ones long D else 0) + (if t=2 then twos long D else 0) := by
  simp only [filler,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    smul_eq_mul,Tile.hits,Tile.left,Tile.paired,Bool.false_and,Bool.false_eq_true,
    if_false,add_zero,mul_ite,mul_one,mul_zero]
  simp only [eq_comm]

private lemma depth_total (hq : q ≤ n/2) (hH : H ≤ q) :
    (∑ i : Rod n q, (H+1-birth n q i)) = poly 1 (chooseFast n) (H+1) := by
  have val (i : Rod n q) : H+1-birth n q i =
      ∑ r ∈ range (H+1), if birth n q i ≤ r then 1 else 0 := by
    have e : (range (H+1)).filter (fun r => birth n q i ≤ r) = Ico (birth n q i) (H+1) := by
      ext r
      simp [and_comm]
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  rw [sum_congr rfl (fun i _ => val i),sum_comm,poly_one]
  apply sum_congr rfl
  intro r hr
  rw [chooseFast_eq,born_by hq (by rw [mem_range] at hr;omega)]

private def parity (H r : ℕ) : ℕ :=
  if r ≤ H ∧ r%2 = H%2 then 1 else 0

private lemma parity_sum (hq : q ≤ n/2) (hn : 0 < n) (hH : H ≤ q) :
    (∑ i : Rod n q, parity H (birth n q i)) = (n-1).choose H := by
  induction H with
  | zero =>
    have a (r) : parity 0 r = if r=0 then 1 else 0 := by unfold parity; split_ifs <;> omega
    simp only [a,born_exact n (Nat.zero_le q),diff_zero,Nat.choose_zero_right]
  | succ H ih =>
    have a (r) : parity (H+1) r + parity H r = if r ≤ H+1 then 1 else 0 := by
      unfold parity
      split_ifs <;> omega
    have b := born_by hq hH
    simp_rw [← a,sum_add_distrib] at b
    rw [ih (by omega)] at b
    have e := Nat.choose_succ_succ (n-1) H
    rw [show (n-1).succ = n by omega] at e
    change n.choose (H+1) = (n-1).choose H + (n-1).choose (H+1) at e
    omega

theorem total_twos (hq : q ≤ n/2) (h0 : 2 ≤ K) (hK : K+2 ≤ q) (long : Bool) :
    (∑ i : Rod n q, twos long (loose K long i)) = supply2 n q K long := by
  cases long with
  | false => simp [twos,supply2]
  | true =>
    have e (i : Rod n q) :
        twos true (loose K true i) = parity (q-K-2) (birth n q i) := by
      rw [loose_formula h0 hK]
      simp only [twos,parity,if_true]
      split_ifs <;> omega
    simp only [e,supply2,if_true,chooseFast_eq]
    exact parity_sum hq (by omega) (by omega)

theorem total_ones (hq : q ≤ n/2) (h0 : 2 ≤ K) (hK : K+2 ≤ q) (long : Bool) :
    (∑ i : Rod n q, ones long (loose K long i)) = supply1 n q K long := by
  have v := depth_total hq (H:=q-K) (by omega)
  cases long with
  | false =>
    simp only [ones,supply1,Bool.false_eq_true,if_false,loose_formula h0 hK,add_zero]
    exact v
  | true =>
    have c : (∑ i : Rod n q, (2*ones true (loose K true i) +
        3*twos true (loose K true i))) = ∑ i : Rod n q, loose K true i :=
      sum_congr rfl (fun i _ => long_count (no_single h0 hK i))
    rw [sum_add_distrib,← mul_sum,← mul_sum,total_twos hq h0 hK] at c
    have e : (∑ i : Rod n q, loose K true i) =
        poly 1 (chooseFast n) (q-K+1) + diff n (q-K) := by
      simp only [loose_formula h0 hK,if_true,sum_add_distrib,v,born_exact n (Nat.sub_le q K)]
    rw [e] at c
    simp only [supply1,if_true]
    omega

theorem total_fillers (hq : q ≤ n/2) (h0 : 2 ≤ K) (hK : K+2 ≤ q) (long : Bool) (t : ℕ) :
    (∑ i : Rod n q, ((filler long (loose K long i)).map (Tile.hits t)).sum) =
      supply n q K long t := by
  simp only [filler_hits,sum_add_distrib,sum_ite_irrel,sum_const_zero,
    total_ones hq h0 hK,total_twos hq h0 hK,supply]

end Furedi.Outer.FiniteTable
