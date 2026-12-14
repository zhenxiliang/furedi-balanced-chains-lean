import RWFastAux

/-! Point and prefix lookups on a packed pair of interval histograms.
For all numerical tables, even a malformed table cannot turn an
overflow into an accepted count. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1000000

structure BandDigits where
  low : Digits
  high : Digits

lemma Band.ext {x y : Band} (hl : x.lo = y.lo) (hh : x.hi = y.hi) : x = y := by
  cases x
  cases y
  congr

namespace BandDigits
variable {h : ℕ} {key : ℕ → ℕ} {f : ℕ → Band}

def pack (h : ℕ) (key : ℕ → ℕ) (f : ℕ → Band) : BandDigits :=
  let xs := List.range (Reserve.middle h).d₁
  ⟨Digits.pack xs (fun i => key (i+1)) (fun i => (f (i+1)).lo),
    Digits.pack xs (fun i => key (i+1)) (fun i => (f (i+1)).hi)⟩

def all (p : BandDigits) : Band := ⟨p.low.total,p.high.total⟩
def valid (p : BandDigits) := p.low.valid && p.high.valid
def point (p : BandDigits) (j : ℕ) : Band := ⟨p.low.atKey j,p.high.atKey j⟩
def prior (p : BandDigits) (j : ℕ) : Band := ⟨p.low.prior j,p.high.prior j⟩

lemma all_eq (h : ℕ) (key : ℕ → ℕ) (f : ℕ → Band) :
    (pack h key f).all = gather h f := by
  apply Band.ext <;>
    simp only [all,pack,Digits.pack,gather,Band.total_lo,Band.total_hi,list_range_sum]

lemma point_eq (v : (pack h key f).valid) (j : ℕ) :
    (pack h key f).point j = gather h (fun d => select (key d == j) (f d)) := by
  simp only [valid,pack,Bool.and_eq_true] at v
  apply Band.ext
  · simp only [point,pack,Digits.key_eq v.1,gather,Band.total_lo,list_range_sum]
    apply sum_congr rfl
    intro i _
    simp only [select,beq_iff_eq]
    split <;> rfl
  simp only [point,pack,Digits.key_eq v.2,gather,Band.total_hi,list_range_sum]
  apply sum_congr rfl
  intro i _
  simp only [select,beq_iff_eq]
  split <;> rfl

lemma prior_eq (v : (pack h key f).valid) (j : ℕ) :
    (pack h key f).prior j = gather h (fun d => select (decide (key d < j)) (f d)) := by
  simp only [valid,pack,Bool.and_eq_true] at v
  apply Band.ext
  · simp only [prior,pack,Digits.prior_eq v.1,gather,Band.total_lo,list_range_sum]
    apply sum_congr rfl
    intro i _
    simp only [select,decide_eq_true_eq]
    split <;> rfl
  simp only [prior,pack,Digits.prior_eq v.2,gather,Band.total_hi,list_range_sum]
  apply sum_congr rfl
  intro i _
  simp only [select,decide_eq_true_eq]
  split <;> rfl

lemma select_all (h : ℕ) (key : ℕ → ℕ) (f : ℕ → Band) (b : Bool) :
    select b (pack h key f).all = gather h (fun d => select b (f d)) := by
  rw [all_eq]
  cases b
  · apply Band.ext <;> simp [select,gather,Band.total_lo,Band.total_hi]
  rfl

end BandDigits
end Furedi.Outer.Design.Middle
