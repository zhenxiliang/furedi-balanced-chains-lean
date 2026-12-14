import PProfile

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Panels
open Round Rewire
variable {a b l u r k B N : ℕ} {x y z : ℝ}


structure Hinge where
  lo : ℤ
  hi : ℤ
def Hinge.union (x y : Hinge) : Hinge := ⟨min x.lo y.lo,max x.hi y.hi⟩
def Hinge.encloses (x : Hinge) (z : ℝ) := signed x.lo ≤ z ∧ z ≤ signed x.hi
def Hinge.null : Hinge := ⟨0,0⟩

lemma Hinge.inl {x y : Hinge} (h : x.encloses z) : (x.union y).encloses z :=
  ⟨(Round.mono.mpr (min_le_left _ _)).trans h.1,h.2.trans (Round.mono.mpr (le_max_left _ _))⟩

lemma Hinge.inr {x y : Hinge} (h : y.encloses z) : (x.union y).encloses z :=
  ⟨(Round.mono.mpr (min_le_right _ _)).trans h.1,h.2.trans (Round.mono.mpr (le_max_right _ _))⟩

namespace Panel
variable (C : Panel)

def rangeAt (l u : ℕ) : Hinge := ⟨C.bot l u,C.top l u⟩

def boxOf (top width : ℕ) : ℕ → Hinge
  | 0 => C.rangeAt (top-width) top
  | k+1 => (C.rangeAt (top-width) top).union (boxOf (top-width) width k)

def focus (pieces t : ℕ) : Hinge :=
  let v := C.boxOf (t*100) (roundUp C.ru (pieces+1)) pieces
  if t*C.lo<10000 then v.union Hinge.null else v

namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (D : Base n m q h X long)
include E D

lemma range_at (l u : ℕ) (h₀ : 0 < i) (hi : i≤3*h)
    (a : val l ≤ (i:ℝ)/h) (b : (i:ℝ)/h ≤ val u) :
    (C.rangeAt l u).encloses (psiRatio n q h X long i) :=
  E.envelope D h₀ hi a b

lemma boxes (top w k : ℕ) (h₀ : 0 < i) (hi : i≤3*h)
    (a : val (top-w*(k+1)) ≤ (i:ℝ)/h) (b : (i:ℝ)/h ≤ val top) :
    (C.boxOf top w k).encloses (psiRatio n q h X long i) := by
  induction k generalizing top with
  | zero =>
    rw [boxOf]
    apply E.range_at D _ _ h₀ hi _ b
    simpa using a
  | succ k ih =>
    rw [boxOf]
    rcases le_total (val (top-w)) ((i:ℝ)/h) with c|c
    · exact Hinge.inl (E.range_at D _ _ h₀ hi c b)
    apply Hinge.inr
    refine ih _ ?_ c
    rwa [show top - w - w*(k+1)=top-w*(k.succ+1) by rw [Nat.succ_eq_add_one,Nat.mul_add w (k+1) 1,mul_one];omega]

lemma query (pieces t : ℕ) (ht : t≤30000) :
    (C.focus pieces t).encloses (psiRatio n q h X long (t*h/10000)) := by
  have hp : (0:ℝ)<h := by exact_mod_cast show 0<h by have := E.height;omega
  let i := t*h/10000
  let w := roundUp C.ru (pieces+1)
  let v := C.boxOf (t*100) w pieces
  have g (p : 0 < i) : v.encloses (psiRatio n q h X long i) := by
    have xy : (t:ℝ)*h < ((i:ℝ)+1)*10000 := by
      exact_mod_cast show t*h < (i+1)*10000 by unfold i;omega
    have u : 10000*(i:ℝ)≤t*h := by exact_mod_cast Nat.mul_div_le (t*h) 10000
    have i₁ : i≤3*h := by have := Nat.mul_le_mul_right h ht;unfold i;omega
    apply E.boxes D _ _ _ p i₁
    · have r : val C.ru ≤ val (w*(pieces+1)) :=
        val_mono.mpr (roundUp_bounds C.ru (Nat.succ_pos _)).1
      rw [val_cut,max_le_iff,scale100]
      refine ⟨by positivity,?_⟩
      have a : (t:ℝ)/10000 ≤ (i:ℝ)/h + 1/h := by
        rw [← add_div,div_le_div_iff₀ (by norm_num) hp]
        exact xy.le
      linarith only [a,E.inverse.2,r]
    rw [scale100,div_le_div_iff₀ hp (by norm_num)]
    linarith only [u]
  unfold focus
  dsimp only
  split
  · rcases Nat.eq_zero_or_pos i with e|e
    · apply Hinge.inr
      change Hinge.null.encloses (psiRatio n q h X long i)
      simp [Hinge.null,Hinge.encloses,psiRatio,e,D.psi_zero,Round.zero]
    exact Hinge.inl (g e)
  next e =>
    have f := Nat.mul_le_mul_left t E.lower
    exact g (by unfold i;omega)

end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
