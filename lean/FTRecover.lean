import FTPoly

/-! Extract each integer equation from the packed certificate. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {K d : ℕ} {s : Stock}

def supply2 (n q K : ℕ) (long : Bool) : ℕ :=
  if long then chooseFast (n-1) (q-K-2) else 0

def supply1 (n q K : ℕ) (long : Bool) : ℕ :=
  let H := q-K
  let v := poly 1 (chooseFast n) (H+1)
  if long then (v + diff n H - 3*supply2 n q K long)/2 else v

def supply (n q K : ℕ) (long : Bool) (t : ℕ) : ℕ :=
  (if t=1 then supply1 n q K long else 0) + (if t=2 then supply2 n q K long else 0)

def tally (n q K d : ℕ) (long : Bool) (s : Stock) (t : ℕ) : ℕ :=
  st s (Pattern.hits t) + supply n q K long t + if t=0 then d else 0

structure Header (n m q h K d : ℕ) (long style : Bool) : Prop extends Params n m q h where
  types : 3 ≤ h
  short : 2 ≤ K
  room : K+2 ≤ q
  space : d ≤ n.choose (q-5)
  empty : 0 < d → long = false ∧ style = false

structure Plan (n m q h K d : ℕ) (long style : Bool) (s : Stock) : Prop where
  head : Header n m q h K d long style
  stock : testStock h K long style s
  cols : ∀ k, 1 ≤ k → k ≤ K → copiesAt s long k = source n q K long k
  items : ∀ t<h, tally n q K d long s t = demand n q t

lemma poly_filler (hh : 3 ≤ h) (B n q K : ℕ) (long : Bool) :
    poly B (supply n q K long) h = fillerCode B n q K long := by
  unfold supply
  rw [poly_add,poly_entry B (by omega : 1<h),poly_entry B (by omega : 2<h),pow_one]
  cases long <;> simp [supply1,supply2,fillerCode]

lemma poly_tally (hs : testStock h K long style s) (hh : 3 ≤ h) (B n q d : ℕ) :
    poly B (tally n q K d long s) h = st s (pcode B) + fillerCode B n q K long + d := by
  unfold tally
  rw [poly_add,poly_add,hits_poly hs,poly_filler hh,poly_entry B (by omega : 0<h),
    pow_zero,mul_one]

lemma source_lt (hn : 0 < n) (q K k : ℕ) (long : Bool) :
    source n q K long k < codeBase n := by
  have a := diff_bound hn (q+1-k)
  have b := diff_bound hn (q-K)
  have c := Nat.choose_le_two_pow n (q-K-long.toNat) hn
  rw [codeBase,pow_add,source,chooseFast_eq]
  split_ifs <;> omega

lemma target_lt (hn : 0 < n) (q t : ℕ) :
    target n q t < codeBase n := by
  have a := diff_bound hn (q+t+1)
  have b := Nat.choose_le_two_pow n (q+1) hn
  rw [codeBase,pow_add,target,chooseFast_eq]
  split <;> omega

lemma header (a : testParams n m q h K d long style) : Header n m q h K d long style := by
  simp only [testParams,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true,
    decide_eq_true_eq,beq_iff_eq,chooseFast_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,j⟩,k⟩,l⟩,r⟩ := a
  exact ⟨⟨a,b,c,by omega,f,g⟩,e,l,r,j,fun h => by simpa using k.resolve_left h.ne'⟩

lemma extract_cols (hn : 0 < n) (hs : testStock h K long style s)
    (hb : st s (fun _ => 1) < codeBase n)
    (eq : st s (fun p => (codeBase n)^(p.extent long)) =
      codeBase n * poly (codeBase n) (fun i => source n q K long (i+1)) K) :
    ∀ k, 1 ≤ k → k ≤ K → copiesAt s long k = source n q K long k := by
  have p : 0 < codeBase n := by unfold codeBase;positivity
  have a := copies_poly hs 1
  simp only [one_mul,one_pow] at a
  rw [← copies_poly hs] at eq
  have e := poly_unique p (digit_bound (a.trans_lt hb))
    (fun i _ => source_lt hn q K (i+1) long) (Nat.eq_of_mul_eq_mul_left p eq)
  rintro (_|k) hk hl
  · omega
  exact e k hl

lemma extract_items (hn : 0 < n) (hh : 3 ≤ h) (hs : testStock h K long style s)
    (hb : st s (pcode 1) + fillerCode 1 n q K long + d < codeBase n)
    (eq : st s (pcode (codeBase n)) + fillerCode (codeBase n) n q K long + d =
      poly (codeBase n) (target n q) h) :
    ∀ t<h, tally n q K d long s t = demand n q t := by
  have p : 0 < codeBase n := by unfold codeBase;positivity
  rw [← poly_tally hs hh] at hb eq
  have a := poly_unique p (digit_bound hb) (fun i _ => target_lt hn q i) eq
  exact fun t ht => (a t ht).trans (target_eq _ _ _)

theorem recover (hc : check n m q h K d long style s) : Plan n m q h K d long style s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩ := hc
  have d := header a
  have hn : 0 < n := by have := d.dim;omega
  exact ⟨d,b,extract_cols hn b c f,extract_items hn d.types b e g⟩

end Furedi.Outer.FiniteTable
