import FBalls
import TenJump

/-!
The incidence graph of two consecutive layers. The kernel is defined on
all subsets with zero rows outside the two active ranks.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi

variable {n r : ℕ} {x y z : Cube n}
set_option maxHeartbeats 1000000

def nodes (n r : ℕ) := lev n r ∪ lev n (r+1)

def near (r : ℕ) (x : Cube n) : Finset (Cube n) :=
  if x.card = r then upper r x else if x.card = r+1 then lower r x else ∅

def deg (r : ℕ) (x : Cube n) : ℝ := (near r x).card

def slot (r : ℕ) (p q : ℝ) (x : Cube n) : ℝ := if x.card = r then p else q

@[simp] theorem in_nodes : x ∈ nodes n r ↔ x.card = r ∨ x.card = r+1 := by
  simp [nodes]

@[simp] theorem in_upper : y ∈ upper r x ↔ y.card = r+1 ∧ x ⊆ y := by
  simp [upper]
@[simp] theorem in_lower : x ∈ lower r y ↔ x.card = r ∧ x ⊆ y := by
  simp [lower]
@[simp] theorem in_edges {e : Cube n × Cube n} :
    e ∈ edges n r ↔ e.1.card = r ∧ e.2.card = r+1 ∧ e.1 ⊆ e.2 := by
  simp [edges,and_assoc]

theorem separate (n r) : Disjoint (lev n r) (lev n (r+1)) := by
  apply disjoint_left.mpr
  intro x a b
  simp only [in_lev] at *
  omega

theorem near_left (h : x.card = r) : near r x = upper r x := if_pos h
theorem near_right (h : y.card = r+1) : near r y = lower r y := by
  simp [near,h]

theorem near_pair (h : y ∈ near r x) :
    (x.card = r ∧ y.card = r+1 ∧ x ⊆ y) ∨
      (y.card = r ∧ x.card = r+1 ∧ y ⊆ x) := by
  unfold near at h
  split at h
  · exact .inl ⟨by assumption,in_upper.mp h⟩
  split at h
  · exact .inr ⟨(in_lower.mp h).1,by assumption,(in_lower.mp h).2⟩
  simp at h

theorem near_symm (h : y ∈ near r x) : x ∈ near r y := by
  rcases near_pair h with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw [near_right b]; exact in_lower.mpr ⟨a,c⟩
  rw [near_left a]; exact in_upper.mpr ⟨b,c⟩

theorem near_target (h : y ∈ near r x) : y ∈ nodes n r := by
  rw [in_nodes]
  rcases near_pair h with h|h
  · exact .inr h.2.1
  exact .inl h.1

theorem near_flip (h : y ∈ near r x) : y ∈ ball x 1 := by
  rcases near_pair h with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact ball_up c (by omega)
  exact ball_symm (ball_up c (by omega))

theorem upper_card (h : x.card = r) : (upper r x).card = n-r := by
  have le : x.card ≤ r+1 := by omega
  have u := Route.interval_count x univ (subset_univ x) le
  rw [card_univ,Fintype.card_fin,h,show r+1-r=1 by omega,Nat.choose_one_right] at u
  convert u using 2
  ext; simp [and_comm]

theorem lower_card (h : y.card = r+1) : (lower r y).card = r+1 := by
  have e : lower r y = y.powersetCard r := by
    ext; simp [mem_powersetCard,and_comm]
  rw [e,card_powersetCard,h,← Nat.choose_symm (Nat.le_succ r),
    show r+1-r=1 by omega,Nat.choose_one_right]

theorem deg_left (h : x.card = r) : deg r x = ((n-r:ℕ):ℝ) := by
  rw [deg,near_left h,upper_card h]
theorem deg_right (h : y.card = r+1) : deg r y = ((r+1:ℕ):ℝ) := by
  rw [deg,near_right h,lower_card h]

theorem deg_nn (r) (x : Cube n) : 0 ≤ deg r x := Nat.cast_nonneg _
theorem deg_pos (hr : r < n) (hx : x ∈ nodes n r) : 0 < deg r x := by
  rcases in_nodes.mp hx with h|h
  · rw [deg_left h];exact Nat.cast_pos.mpr (by omega)
  rw [deg_right h]; positivity

structure Central (n r : ℕ) : Prop where
  first : n ≤ 3*(r+1)
  last : 3*r ≤ 2*n
  pos : 0 < n

theorem Central.lt (h : Central n r) : r < n := by
  have := h.pos
  have := h.last
  omega

theorem Central.deg (h : Central n r) (hx : x ∈ nodes n r) :
    (n:ℝ) ≤ 4 * Furedi.deg r x := by
  have := h.first
  have := h.last
  rcases in_nodes.mp hx with a|a
  · rw [deg_left a]
    exact_mod_cast (by omega : n ≤ 4*(n-r))
  rw [deg_right a]
  exact_mod_cast (by omega : n ≤ 4*(r+1))

theorem edge_sum_left {M : Type} [AddCommMonoid M] (r) (f : Cube n → Cube n → M) :
    (∑ e ∈ edges n r, f e.1 e.2) = ∑ x ∈ lev n r, ∑ y ∈ upper r x, f x y := by
  simp only [edges,upper,sum_filter,sum_product]

theorem edge_sum_right {M : Type} [AddCommMonoid M] (r) (f : Cube n → Cube n → M) :
    (∑ e ∈ edges n r, f e.1 e.2) = ∑ y ∈ lev n (r+1), ∑ x ∈ lower r y, f x y := by
  simp only [edges,lower,sum_filter,sum_product_right]

theorem directed_sum {M : Type} [AddCommMonoid M] (r)
    (f : Cube n → Cube n → M) :
    (∑ x ∈ nodes n r, ∑ y ∈ near r x, f x y) =
    ∑ e ∈ edges n r, (f e.1 e.2 + f e.2 e.1) := by
  rw [nodes,sum_union (separate _ _),sum_add_distrib,edge_sum_left r f,
    edge_sum_right r (fun x y => f y x)]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x h;rw [near_left (in_lev.mp h)]
  apply sum_congr rfl
  intro y h;rw [near_right (in_lev.mp h)]

theorem sum_degree (n r) : ∑ x ∈ nodes n r, deg r x = 2 * (edges n r).card := by
  have e := directed_sum (n:=n) r (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [deg_function]
  linarith
  where deg_function : deg (n:=n) r = (fun x => ((near r x).card:ℝ)) := rfl

theorem edge_card_left (n r : ℕ) :
    (edges n r).card = n.choose r * (n-r) := by
  have e := edge_sum_left (n:=n) r (fun _ _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [e, sum_congr (s₂:=lev n r) (g:=fun _ => n-r) rfl (fun x h => upper_card (in_lev.mp h)),
    sum_const,smul_eq_mul,lev_card]

theorem edge_card_right (n r : ℕ) :
    (edges n r).card = n.choose (r+1) * (r+1) := by
  have e := edge_sum_right (n:=n) r (fun _ _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [e, sum_congr (s₂:=lev n (r+1)) (g:=fun _ => r+1) rfl (fun x h => lower_card (in_lev.mp h)),
    sum_const,smul_eq_mul,lev_card]

theorem edge_pos (hr : r < n) : 0 < (edges n r).card := by
  rw [edge_card_left]
  exact Nat.mul_pos (Nat.choose_pos hr.le) (by omega)
end Furedi
