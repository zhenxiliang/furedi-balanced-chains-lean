import GFiniteDigit

/-!
# Packed transportation certificates

Each word is source + 2^16 target + 2^32 weight. Colour zero denotes an
extra point. Four bits per colour suffice for each of the two bounds in
these instances. The packing affects only the space taken by the input.
-/
open Finset BooleanExtensions
namespace Furedi.Transport.Packed

def src (a : ℕ) := a % 65536
def dst (a : ℕ) := (a >>> 16) % 65536
def weight (a : ℕ) := a >>> 32
def entry (t i : ℕ) := (t >>> (4*i)) % 16

def volume (n : ℕ) := 2^n
def width (n : ℕ) := n.factorial / ((n/2).factorial * (n-n/2).factorial)

lemma width_eq (n : ℕ) : width n = W n :=
  (Nat.choose_eq_factorial_div_factorial (Nat.div_le_self _ _)).symm

def tally (f : ℕ → ℕ) (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::xs => (weight a <<< (bits * f a)) + tally f bits xs

def total : List ℕ → ℕ
  | [] => 0
  | a::xs => weight a + total xs

def check (g : List ℕ) (lo hi : ℕ) (xs : List ℕ) : Bool :=
  let m := width g.sum
  let bits := g.sum+2
  let v := volume g.sum
  let b := 2^bits
  let goal := Block.inventory g b * b + m
  decide (v + m < b) && decide (total xs < b) &&
    tally src bits xs == goal && tally dst bits xs == goal &&
    xs.all (fun a => Block.allowed g (v / m) (entry lo) (entry hi) (src a) (dst a))

lemma map_sum (xs : List ℕ) (f : ℕ → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  have h := List.map_ofFn (n:=xs.length) xs.get f
  rw [List.ofFn_get] at h
  rw [h,List.sum_ofFn]
  rfl

lemma total_eq (xs : List ℕ) : total xs = ∑ i, weight (xs.get i) := by
  rw [← map_sum]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total,ih]

lemma tally_eq (f : ℕ → ℕ) (bits : ℕ) (xs : List ℕ) :
    tally f bits xs = ∑ i, weight (xs.get i) * (2^bits) ^ f (xs.get i) := by
  rw [← map_sum xs (fun a => weight a * (2^bits) ^ f a)]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [tally,Nat.shiftLeft_eq,pow_mul,ih]

theorem sound (g : List ℕ) (lo hi : ℕ) (xs : List ℕ) (hc : check g lo hi xs = true) :
    BalancedMin g.sum := by
  simp only [check,width_eq,volume,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hv,ht⟩,hs⟩,hd⟩,he⟩ := hc
  let m := W g.sum
  have hm : 0 < m := Nat.choose_pos (Nat.div_le_self _ _)
  have hb : Fintype.card (Breaks.Aug g.sum m) < 2^(g.sum+2) := by
    simpa [Breaks.Aug,Cube,Fintype.card_finset,m] using hv
  rw [total_eq] at ht
  rw [tally_eq,← Block.inventory_code] at hs hd
  exact Block.partition hm rfl
    (Radix.marginal (f := src ∘ xs.get) (w := weight ∘ xs.get) _ hb ht hs)
    (Radix.marginal (f := dst ∘ xs.get) (w := weight ∘ xs.get) _ hb ht hd)
    (lo := entry lo) (hi := entry hi) (fun i _ => he _ (List.get_mem xs i))

end Furedi.Transport.Packed
