import FTCheck

/-! Exact recovery of the digit counts in both vectors of the checker. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {B k d K : ℕ} {s : Stock} {f g : ℕ → ℕ}

@[simp] theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih =>
    rw [chooseFast,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]

lemma diff_zero (n : ℕ) : diff n 0 = 1 := by simp [diff]

lemma diff_succ (n k : ℕ) : diff n (k+1) = n.choose (k+1) - n.choose k := by simp [diff]

lemma diff_bound (hn : 0 < n) (k : ℕ) : diff n k < 2^n := by
  rw [diff,chooseFast_eq]
  exact (Nat.sub_le _ _).trans_lt (Nat.choose_le_two_pow _ _ hn)

lemma target_eq (n q t : ℕ) : target n q t = demand n q t := by
  simp only [target,demand,chooseFast_eq,diff_succ]

lemma poly_sum (B : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    poly B f k = ∑ i ∈ range k, f i * B^i := by
  induction k with
  | zero => simp [poly]
  | succ k ih => rw [poly,ih,sum_range_succ,add_comm]

lemma poly_one (f : ℕ → ℕ) (k : ℕ) : poly 1 f k = ∑ i ∈ range k, f i := by
  simp [poly_sum]

lemma poly_lt (hf : ∀ i<k, f i < B) : poly B f k < B^k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    rw [poly,pow_succ']
    apply lt_of_lt_of_le (Nat.add_lt_add_left (ih (fun i hi => hf i (by omega))) _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hf k (Nat.lt_succ_self k))

lemma top_digit (hb : 0 < B) (hf : ∀ i<k, f i < B) :
    poly B f (k+1) / B^k = f k := by
  rw [poly,add_comm,Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
    Nat.div_eq_of_lt (poly_lt hf),zero_add]

theorem poly_unique (hb : 0 < B) (hf : ∀ i<k, f i < B) (hg : ∀ i<k, g i < B)
    (e : poly B f k = poly B g k) : ∀ i<k, f i = g i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have a : ∀ i<k, f i < B := fun i hi => hf i (by omega)
    have b : ∀ i<k, g i < B := fun i hi => hg i (by omega)
    have t : f k = g k := by rw [← top_digit hb a,e,top_digit hb b]
    rw [poly,poly,t,Nat.add_left_cancel_iff] at e
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
    · exact t
    exact ih a b e _ h

lemma digit_bound (h : poly 1 f k < B) : ∀ i<k, f i < B := by
  rw [poly_one] at h
  exact fun i hi => lt_of_le_of_lt (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) h

lemma poly_add (B k : ℕ) (f g : ℕ → ℕ) :
    poly B (fun i => f i + g i) k = poly B f k + poly B g k := by
  simp only [poly_sum,add_mul,sum_add_distrib]

lemma poly_entry (B : ℕ) (ht : t < k) (d : ℕ) :
    poly B (fun i => if i=t then d else 0) k = d*B^t := by
  simp only [poly_sum,ite_mul,zero_mul,sum_ite_eq',if_pos (mem_range.mpr ht)]

lemma st_poly (s : Stock) (B k : ℕ) (f : Pattern → ℕ → ℕ) :
    poly B (fun i => st s (fun p => f p i)) k =
      st s (fun p => poly B (f p) k) := by
  induction s with
  | nil => simp [poly_sum,st]
  | cons x xs ih =>
    have e (g : Pattern → ℕ) : st (x::xs) g = x.1*g x.2 + st xs g := by simp [st]
    simp only [e,poly_add,ih]
    simp only [poly_sum,mul_assoc,mul_sum]

lemma st_congr {f g : Pattern → ℕ} (h : ∀ x ∈ s, f x.2 = g x.2) :
    st s f = st s g := by
  rw [st,st,List.map_congr_left (l:=s) (f:=fun x => x.1 * f x.2)
    (g:=fun x => x.1 * g x.2) (fun x hx => congrArg (x.1 * ·) (h x hx))]

lemma tile_poly (B : ℕ) {w : Tile} (hw : w.fits h) :
    poly B (fun t => w.hits t) h = tcode B w := by
  obtain ⟨a,b⟩ := Tile.fits_iff.mp hw
  by_cases e : w.paired
  · simp only [Tile.hits,tcode,e,if_true,Bool.true_and,beq_iff_eq]
    simp_rw [eq_comm (a:=w.left),eq_comm (a:=w.right)]
    rw [poly_add,poly_entry B a,poly_entry B b,one_mul,one_mul]
  simp only [Tile.hits,tcode,e,if_false,Bool.false_and,Bool.false_eq_true,add_zero]
  simp_rw [eq_comm (a:=w.left)]
  rw [poly_entry B a,one_mul]

lemma pattern_poly (B : ℕ) {p : Pattern} (hp : p.valid h long style) :
    poly B (fun t => p.hits t) h = pcode B p := by
  rw [poly_sum,pcode,← p.sum_tile]
  simp only [Pattern.hits,← Pattern.sum_tile,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← poly_sum B (fun t => (p.tile i).hits t),tile_poly B (Pattern.fits_all hp i)]

lemma ok_stock (hs : testStock h K long style s) (x : ℕ × Pattern) (hx : x ∈ s) :
    x.2.valid h long style ∧ 0 < x.2.extent long ∧ x.2.extent long ≤ K := by
  have e := List.all_eq_true.mp hs x hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

def copiesAt (s : Stock) (long : Bool) (k : ℕ) : ℕ :=
  st s fun p => if k = p.extent long then 1 else 0

lemma copies_poly (hs : testStock h K long style s) (B : ℕ) :
    B * poly B (fun i => copiesAt s long (i+1)) K = st s (fun p => B ^ p.extent long) := by
  unfold copiesAt
  rw [st_poly s B K (fun p i => if i+1 = p.extent long then 1 else 0)]
  unfold st
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨_,a,b⟩ := ok_stock hs x hx
  have e (i) : (if i+1 = x.2.extent long then 1 else 0 : ℕ) =
      (if i = x.2.extent long-1 then 1 else 0) := by split_ifs <;> omega
  dsimp only
  simp_rw [e]
  rw [poly_entry B (show x.2.extent long-1 < K by omega),one_mul,
    mul_left_comm,← pow_succ',Nat.sub_add_cancel a]

lemma hits_poly (hs : testStock h K long style s) (B : ℕ) :
    poly B (fun i => st s (Pattern.hits i)) h = st s (pcode B) := by
  rw [st_poly s B h (fun p i => p.hits i)]
  exact st_congr fun x hx => pattern_poly B (ok_stock hs _ hx).1

end Furedi.Outer.FiniteTable
