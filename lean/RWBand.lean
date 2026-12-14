import RWParameters

/-!
# Integer intervals for the medium-height calculation

An entry bounds a count divided by W and multiplied by S. The predicate
uses only cross products, with no rounding hidden in its meaning.
Subtraction of counts is truncated at zero.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire

def S : ℕ := 10^13

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Repr, DecidableEq

namespace Band

def Holds (I : Band) (n x : ℕ) : Prop :=
  I.lo*W n ≤ x*S ∧ x*S ≤ I.hi*W n

def constant (a : ℕ) : Band := ⟨a,a⟩
def add (I J : Band) : Band := ⟨I.lo + J.lo,I.hi + J.hi⟩
def sub (I J : Band) : Band := ⟨I.lo - J.hi,I.hi - J.lo⟩
def times (I : Band) (a : ℕ) : Band := ⟨a * I.lo,a * I.hi⟩
def least (I J : Band) : Band := ⟨min I.lo J.lo,min I.hi J.hi⟩
def most (I J : Band) : Band := ⟨max I.lo J.lo,max I.hi J.hi⟩
def meet (I J : Band) : Band := ⟨max I.lo J.lo,min I.hi J.hi⟩
def optional (I : Band) : Band := ⟨0,I.hi⟩
def widen (I : Band) (a : ℕ) : Band := ⟨I.lo-a,I.hi+a⟩

instance : Zero Band := ⟨constant 0⟩
instance : Add Band := ⟨add⟩
instance : Sub Band := ⟨sub⟩

variable {I J : Band} {n x y : ℕ}

@[simp] lemma lo_zero : (0 : Band).lo = 0 := rfl
@[simp] lemma hi_zero : (0 : Band).hi = 0 := rfl
@[simp] lemma lo_add (I J : Band) : (I+J).lo = I.lo+J.lo := rfl
@[simp] lemma hi_add (I J : Band) : (I+J).hi = I.hi+J.hi := rfl
@[simp] lemma lo_sub (I J : Band) : (I-J).lo = I.lo-J.hi := rfl
@[simp] lemma hi_sub (I J : Band) : (I-J).hi = I.hi-J.lo := rfl

lemma zero (n : ℕ) : (0 : Band).Holds n 0 := by simp [Holds]

lemma whole (n : ℕ) : (constant S).Holds n (W n) := by
  simp [Holds,constant,mul_comm]

namespace Holds

lemma add (hx : I.Holds n x) (hy : J.Holds n y) : (I+J).Holds n (x+y) := by
  simp only [Holds,lo_add,hi_add,add_mul]
  exact ⟨Nat.add_le_add hx.1 hy.1,Nat.add_le_add hx.2 hy.2⟩

lemma sub (hx : I.Holds n x) (hy : J.Holds n y) : (I-J).Holds n (x-y) := by
  simp only [Holds,lo_sub,hi_sub,Nat.sub_mul]
  unfold Holds at hx hy
  omega

lemma times (hx : I.Holds n x) (a : ℕ) : (I.times a).Holds n (a*x) := by
  simp only [Holds,Band.times,mul_assoc]
  exact ⟨Nat.mul_le_mul_left a hx.1,Nat.mul_le_mul_left a hx.2⟩

lemma least (hx : I.Holds n x) (hy : J.Holds n y) : (I.least J).Holds n (min x y) := by
  simp only [Holds,Band.least,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact ⟨min_le_min hx.1 hy.1,min_le_min hx.2 hy.2⟩

lemma most (hx : I.Holds n x) (hy : J.Holds n y) : (I.most J).Holds n (max x y) := by
  simp only [Holds,Band.most,max_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact ⟨max_le_max hx.1 hy.1,max_le_max hx.2 hy.2⟩

lemma meet (hx : I.Holds n x) (hy : J.Holds n x) : (I.meet J).Holds n x := by
  simp only [Holds,Band.meet,max_mul_of_nonneg _ _ (Nat.zero_le _),
    min_mul_of_nonneg _ _ (Nat.zero_le _)]
  exact ⟨max_le hx.1 hy.1,le_min hx.2 hy.2⟩

lemma optional (hx : I.Holds n x) (hy : y ≤ x) : I.optional.Holds n y :=
  ⟨by simp [Band.optional],(Nat.mul_le_mul_right _ hy).trans hx.2⟩

lemma widen (hx : I.Holds n x) (a : ℕ) : (I.widen a).Holds n x :=
  ⟨(Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hx.1,
    hx.2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

lemma pos (hx : I.Holds n x) (he : 0 < x) : 0 < I.hi := by
  have h := (Nat.mul_pos he (show 0 < S by decide)).trans_le hx.2
  exact Nat.pos_of_mul_pos_right h

lemma compare (hx : I.Holds n x) (hy : J.Holds n y) (h : I.hi ≤ J.lo) : x ≤ y :=
  Nat.le_of_mul_le_mul_right (hx.2.trans ((Nat.mul_le_mul_right _ h).trans hy.1))
    (show 0 < S by decide)

end Holds

/-- Computable sum over the half-open range [0,k). -/
def total (f : ℕ → Band) : ℕ → Band
  | 0 => 0
  | k+1 => total f k + f k

lemma total_holds {k : ℕ} {f : ℕ → Band} {g : ℕ → ℕ}
    (h : ∀ i<k, (f i).Holds n (g i)) :
    (total f k).Holds n (∑ i ∈ range k, g i) := by
  induction k with
  | zero => simpa only [total,sum_range_zero] using zero n
  | succ k ih =>
    rw [total,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

end Band
end Furedi.Outer.Design.Middle
