import XAInput
import OXTemplate
import FTPoly

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

open FiniteTable Real
namespace Tiny
variable {x y : Cube n} {D d : ℕ}

def units : ℕ := 1000000

/-- Integer numerator for a Hoeffding radius with exponent n.
The strict slack of one is also used on the zero-ratio boundary. -/
def refineRoot (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x => refineRoot a t ((x + a/x)/2 + 1)

def guess (a : ℕ) :=
  if a=0 then 1 else
    refineRoot a 8 (if 10^10 ≤ a then 1000000 else if 10^6 ≤ a then 10000
      else if 100 ≤ a then 100 else 10)

def root (n D : ℕ) :=
  let a := n*units^2/(2*D)
  let k := guess a
  if a < k^2 then k else k+1+a

def limit (n u r i : ℕ) :=
  min (chooseFast n r) (2^(n-(u+1)) * poly 1 (chooseFast (u+1)) (r-i))

def piece (n u r i : ℕ) :=
  let base := chooseFast u (u+1-r+i)
  let v := n-(u+1)
  limit n u r i * (root n (base*chooseFast v i) + root n (base*chooseFast v (i+1)))

def normal (n u : ℕ) := poly 1 (fun r => poly 1 (piece n u r) r) u
def topSum (n u : ℕ) := poly 1 (fun i => if i=0 then 0 else piece n u u i) u

def supply (n u : ℕ) : Bool := decide (2*normal n u ≤ chooseFast n u * units)

def special (n q : ℕ) : Bool :=
  let r := chooseFast n q
  let p := chooseFast n (q+1)-r
  decide (0<q ∧ 9*r≤100*p ∧
    20000*n*p*r ≤ q*(n-(q+1))*(100*p-9*r)^2 ∧
    100*topSum n q ≤ 9*(r*units))

def verify (n m q : ℕ) :=
  special n q && (List.range (m-q)).all (fun k => supply n (q+k))

lemma root_ge (n : ℕ) (h : 0 < D) :
    (n:ℝ) * units^2 ≤ (root n D:ℝ)^2 * (2*D) := by
  have a : n*units^2/(2*D) < (root n D)^2 := by
    unfold root
    dsimp only
    split
    · assumption
    generalize n * units ^ 2 / (2*D) = r
    generalize guess r = k
    rw [sq]
    exact lt_of_lt_of_le (by omega : r<k+1+r) (Nat.le_mul_of_pos_right _ (by omega))
  exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0<2*D)).mp a).le

lemma root_cost (n : ℕ) {k : ℕ} (a : root n D ≤ k) (h : 0<D) :
    √((n:ℝ)/(2*D)) ≤ k / units := by
  have pos : (0:ℝ)<units := by norm_num [units]
  have t := root_ge n h
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr a) 2) (show (0:ℝ)≤2*D by positivity)
  rw [sqrt_le_iff,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by positivity,t.trans b⟩

lemma compressed (hu : u<n) (hr : r≤u) (hi : i<r) :
    tail n u r i ≤ limit n u r i := by
  have b := tail_diagonal hu (k:=u+1-r+i) (t:=r-i-1) (by omega)
  have y := single_le_sum (s:=range (u+1)) (f:=fun t => tail n u t (u+1-r+i-(u+1-t)))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hr))
  dsimp only at y
  rw [Nat.add_sub_cancel_left] at y
  rw [Nat.sub_add_cancel (show 1≤r-i by omega)] at b
  simp only [limit,poly_one,chooseFast_eq]
  exact le_min (tail_le_choose hu _ _) (y.trans b)

lemma cap_sum (n u : ℕ) :
    normal n u = ∑ r∈range u,∑ i∈range r,piece n u r i := by
  simp only [normal,poly_one]

end Tiny

def CardTest (n m q : ℕ) := Tiny.verify n m q = true
instance (n m q : ℕ) : Decidable (CardTest n m q) := by unfold CardTest;infer_instance

lemma CardTest.special (check : CardTest n m q) : Tiny.special n q :=
  ((Bool.and_eq_true _ _).mp check).1

lemma CardTest.regular (check : CardTest n m q) {u} (hu : u∈Ico q m) :
    2*Tiny.normal n u ≤ n.choose u * Tiny.units := by
  obtain ⟨a,b⟩ := mem_Ico.mp hu
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp check).2 (u-q) (List.mem_range.mpr (by omega))
  simp only [Tiny.supply,Nat.add_sub_of_le a,FiniteTable.chooseFast_eq,decide_eq_true_eq] at H
  exact H

end
end Furedi.Outer
