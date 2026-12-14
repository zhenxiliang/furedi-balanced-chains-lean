import PMap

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


/-- The compact chart and all of its checks. The geometric hypotheses
of the target matching are kept outside the numeric certificate. -/
structure Map where
  panel : Panel
  pieces : ℕ
  x : ℕ
  y : ℕ
  low : Chart.Atlas
  high : Chart.Atlas
  bins : List Chart.Bin

namespace Map
variable (p : Map)

def table : Chart.Case := ⟨p.low,p.high,p.panel.jump,420,680,p.bins⟩
def model := p.panel.frame p.pieces p.x p.y
def passes := decide (p.x≤30000 ∧ p.y≤30000) && p.table.covers p.model

def Proves (c : Bool) (l u a b : ℕ) : Prop :=
  ∀ {n m q h X:ℕ}, Sizing n m q h X → Base n m q h X c →
    l≤h → h≤u → val a ≤ (X:ℝ)/W n → (X:ℝ)/W n ≤ val b →
    ∀ e : ↥(lev n m) ≃ ↥(lev n (m+1)), (∀ z,z.val⊆(e z).val) → Nonempty (Inner.CentralPartition e)

theorem proves (k : 400 ≤ p.panel.lo) (f : p.panel.stop≤whole)
    (ok : p.passes) : Proves p.panel.high p.panel.lo p.panel.hi p.panel.start p.panel.stop := by
  intro n m q h X s D hlo hhi xs xe e v
  have E : p.panel.Fits n h X p.panel.high := ⟨k,hlo,hhi,xs,xe,f,rfl⟩
  have hh := E.height
  obtain ⟨a,b,t,H⟩ := D.mid_sorted hh
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := E.accurate D H.cuts t p.pieces p.x p.y ok.1.1 ok.1.2
  have ap : a≤q+1 := by have := t.left_hi;have := s.width;omega
  have bp : b≤q+1 := by have := t.right_hi;have := s.width;omega
  have cap : MidExtras D.book (p.table.lo/100000) (p.table.hi/100000) := by
    change MidExtras D.book ((420:ℝ)/100000) ((680:ℝ)/100000)
    rw [show (420:ℝ)/100000=42/10000 by norm_num,show (680:ℝ)/100000=68/10000 by norm_num]
    exact D.mid_additions hh
  exact Chart.solve_central H w s hh E.jump ap bp cap ok.2 e v

lemma link {c : Bool} (p : Proves c l u a r) (q : Proves c l u r b) :
    Proves c l u a b := by
  intro n m v h X s D hlo hhi e k
  rcases le_total ((X:ℝ)/W n) (val r) with w|w
  · exact p s D hlo hhi e w
  exact q s D hlo hhi w k

def Bridge (l u : ℕ) :=
  ∀ {n m q h X:ℕ}, Sizing n m q h X → ∀ {c : Bool}, Base n m q h X c →
    l≤h → h≤u →
    ∀ e : ↥(lev n m) ≃ ↥(lev n (m+1)), (∀ z,z.val⊆(e z).val) → Nonempty (Inner.CentralPartition e)

lemma chain (x : Bridge l r) (y : Bridge (r+1) u) : Bridge l u := by
  intro n m v h X s c D hlo hhi
  rcases le_or_gt h r with p|p
  · exact x s D hlo p
  exact y s D p hhi

lemma cover (x : Proves false l u 0 500000) (y : Proves true l u 500000 1000000) :
    Bridge l u := by
  intro n m v h X s c D hlo hhi
  have w : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos _)
  have v : val 500000 = 1/2 := by norm_num [val]
  have mo := D.mode
  cases c
  · have t : 2*(X:ℝ) ≤ W n := by exact_mod_cast (show 2*X≤W n by simpa using mo)
    exact x s D hlo hhi (by simp [val];positivity)
      (by rw [v,div_le_iff₀ w];linarith only [t])
  have t : (W n:ℝ) ≤ 2*X := by exact_mod_cast (show W n≤2*X by simpa using mo)
  apply y s D hlo hhi (by rw [v,le_div_iff₀ w];linarith only [t])
  change _ ≤ val whole
  rw [total,div_le_iff₀ w,one_mul]
  exact_mod_cast D.rem

end Map
end Panels

end
end Furedi.Outer.Design
