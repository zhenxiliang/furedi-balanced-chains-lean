import GMScale

/-! Integer scalar tests at scale 10¹⁸ for heights at least 400. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Real ExactFlow
variable {a b : ℕ}
set_option exponentiation.threshold 4096

namespace Medium
open Round

def rlo (u : ℕ) := Round.lower (78551*u*(u+25)) (10^13)
def rhi (l : ℕ) := Round.upper (78147*l*l) (10^13)
def glo (l u : ℕ) := 156294*l*rlo u/10^9
def ghi (l u : ℕ) := 158400*u*rhi l/10^9 + 1

def dLoPos (u : ℕ) := 1562*rlo u/1000
def dLoNeg (l u : ℕ) := 2468*u*(u+25)*rhi l/10^11+1
def dHiPos (l : ℕ) := 1571*rhi l/1000+1
def dHiNeg (l u : ℕ) := 2440*l*l*rlo u/10^11
def dlo (l u : ℕ) : ℤ := (dLoPos u:ℤ) - dLoNeg l u
def dhi (l u : ℕ) : ℤ := (dHiPos l:ℤ) - dHiNeg l u

lemma gap_round (a b : ℕ) :
    real (glo a b) ≤ 156294/10^5 * (a/10000:ℝ) * real (rlo b) ∧
    158400/10^5 * (b/10000:ℝ) * real (rhi a) ≤ real (ghi a b) := by
  unfold glo ghi
  constructor
  · refine (roundDown _ (by decide)).trans_eq ?_
    rw [mul_real];push_cast;ring
  refine le_trans (le_of_eq ?_) (Round.roundUp _ (by decide))
  rw [mul_real];push_cast;ring

lemma change_round (a b : ℕ) :
    signed (dlo a b) ≤ 1562/1000 * real (rlo b) -
      2468/1000 * (b/10000:ℝ) * (((b:ℝ)+25)/10000) * real (rhi a) ∧
    1571/1000 * real (rhi a) - 2440/1000 * (a/10000:ℝ) * (a/10000:ℝ) * real (rlo b) ≤
      signed (dhi a b) := by
  rw [dlo,dhi,sub_real,sub_real]
  unfold dLoPos dLoNeg dHiPos dHiNeg
  constructor
  · refine sub_le_sub ((roundDown _ (by decide)).trans_eq ?_)
      (le_trans (le_of_eq ?_) (Round.roundUp _ (by decide)))
    all_goals rw [mul_real];push_cast;ring
  refine sub_le_sub (le_trans (le_of_eq ?_) (Round.roundUp _ (by decide)))
    ((roundDown _ (by decide)).trans_eq ?_)
  all_goals rw [mul_real];push_cast;ring

lemma limits (hh : 400 ≤ h) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    (a/10000:ℝ) ≤ (i:ℝ)/h ∧ (i:ℝ)/h ≤ b/10000 ∧ ((i:ℝ)+1)/h ≤ ((b:ℝ)+25)/10000 := by
  have v : 0<(h:ℝ) := by exact_mod_cast show 0<h by omega
  rw [div_le_div_iff₀ (by norm_num) v,div_le_div_iff₀ v (by norm_num),
    div_le_div_iff₀ v (by norm_num)]
  have e : (i+1)*10000 ≤ (b+25)*h := by rw [add_mul,add_mul,one_mul,mul_comm i];omega
  exact ⟨by exact_mod_cast l.trans_eq (Nat.mul_comm _ _),
    by exact_mod_cast (Nat.mul_comm i _).trans_le u,by exact_mod_cast e⟩

end Medium

namespace Sizing
open Medium
variable (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

theorem mid_rank_bounds (hi : i ≤ 4*h) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    Round.real (rlo b) ≤ ratioAt n m i ∧ ratioAt n m i ≤ Round.real (rhi a) := by
  obtain ⟨k₁,k₂⟩ := s.mid_ratio hh hi
  obtain ⟨xl,xu,xs⟩ := Medium.limits hh l u
  have zl : a/10000 ≤ ((i:ℝ)+1)/h :=
    xl.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  constructor
  · refine (Round.valid _ _ (by decide : 0<10^13)).1.trans (le_trans ?_ k₁)
    rw [exp_le_exp,neg_div,neg_le_neg_iff]
    push_cast
    refine (mul_le_mul (mul_le_mul_of_nonneg_left xu (by positivity)) xs
      (by positivity) (by positivity)).trans_eq ?_
    ring
  refine k₂.trans (le_trans ?_ (Round.valid _ _ (by decide : 0<10^13)).2)
  rw [exp_le_exp,neg_div,neg_le_neg_iff]
  push_cast
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_left xl (show
    0 ≤ (78147/10^5:ℝ) by positivity)) zl (by positivity) (by positivity))
  ring

theorem mid_gap_bounds (hi : i ≤ 4*h) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    Round.real (glo a b) ≤ h*(layerGap n m i:ℝ)/W n ∧
    h*(layerGap n m i:ℝ)/W n ≤ Round.real (ghi a b) := by
  obtain ⟨a₁,a₂⟩ := s.mid_gap_rate hh hi
  obtain ⟨b₁,b₂,_⟩ := Medium.limits hh l u
  obtain ⟨c₁,c₂⟩ := s.mid_rank_bounds hh hi l u
  obtain ⟨x₁,x₂⟩ := Medium.gap_round a b
  rw [s.mid_gap_product hh hi]
  have z := le_trans (by norm_num : (0:ℝ) ≤ 156294/10^5) a₁
  exact ⟨x₁.trans (mul_le_mul (mul_le_mul a₁ b₁ (by positivity) z) c₁
     (Round.nn _) (by positivity)),
    (mul_le_mul (mul_le_mul a₂ b₂ (by positivity) (by positivity)) c₂
      ((Round.nn _).trans c₁) (by positivity)).trans x₂⟩

theorem mid_change_bounds (hi : i ≤ 4*h) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    Round.signed (dlo a b) ≤ (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) -
      layerGap n m i)/W n ∧
    (h:ℝ)^2 * ((layerGap n m (i+1):ℝ) - layerGap n m i)/W n ≤ Round.signed (dhi a b) := by
  obtain ⟨v₁,v₂,v₃,v₄⟩ := s.mid_slope_rate hh hi
  obtain ⟨w₁,w₂,w₃⟩ := Medium.limits hh l u
  obtain ⟨e₁,e₂⟩ := s.mid_rank_bounds hh hi l u
  obtain ⟨t₁,t₂⟩ := Medium.change_round a b
  rw [s.mid_slope hh hi]
  have w₄ : a/10000 ≤ ((i:ℝ)+1)/h :=
    w₁.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have ap := (show 0≤(1562/1000:ℝ) by positivity).trans v₁
  have aq := (show 0≤(2440/1000:ℝ) by positivity).trans v₃
  have ar := (Round.nn _).trans e₁
  have plus := mul_le_mul v₁ e₁ (Round.nn _) ap
  have plus' := mul_le_mul v₂ e₂ ar (by norm_num)
  have minus := mul_le_mul
    (mul_le_mul (mul_le_mul v₃ w₁ (by positivity) aq) w₄ (by positivity) (by positivity))
    e₁ (Round.nn _) (by positivity)
  have minus' := mul_le_mul
    (mul_le_mul (mul_le_mul v₄ w₂ (by positivity) (by positivity)) w₃
      (by positivity) (by positivity))
    e₂ ar (by positivity)
  exact ⟨t₁.trans (sub_le_sub plus minus'),(sub_le_sub plus' minus).trans t₂⟩

end Sizing

end Furedi.Outer.Design
