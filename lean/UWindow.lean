import UJump

/-! Cut the remainder at two whole-rank boundaries. Interpolate between
them and round cumulative amounts, so all intermediate errors are < 1. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {u y z : ℝ} {n i j d l : ℕ}

omit [Target] in
lemma Grid.gap (hy : Grid y) (hz : Grid z) (h : y < z) : y+1 ≤ z := by
  obtain ⟨i,rfl⟩ := hy
  obtain ⟨j,rfl⟩ := hz
  exact_mod_cast (show i+1 ≤ j from Int.add_one_le_of_lt (Int.cast_lt.mp h))

omit [Target] in
lemma Grid.round (hy : Grid y) : (⌊y⌋:ℝ) = y := by
  obtain ⟨i,rfl⟩ := hy
  rw [Int.floor_intCast]

lemma Plan.cross (p : Plan n l u) (ht : 0 < y) (hu : y ≤ K n l u (n+1)) :
    ∃ i, i ≤ n+1 ∧ y ≤ K n l u i ∧ K n l u i ≤ y + w n/10^6 := by
  have h : ∃ i, y ≤ K n l u i := ⟨_,hu⟩
  let i := Nat.find h
  have h1 : i ≤ n+1 := Nat.find_min' h hu
  have h2 : y ≤ K n l u i := Nat.find_spec h
  refine ⟨i,h1,h2,?_⟩
  have hi : 0 < i := by
    by_contra! he
    rw [show i = 0 by omega,p.K_start] at h2
    linarith
  have h3 : ¬ y ≤ K n l u (i-1) := Nat.find_min h (show i-1 < i by omega)
  have ha := (p.K_step (show i-1 ≤ n by omega)).2
  rw [Δ,show i-1+1 = i by omega] at ha
  have hb := p.K_tail (show i-1 ≤ n by omega) (by rw [show i-1+1 = i by omega]; linarith)
  linarith

structure Window (n l : ℕ) (u : ℝ) where
  plan : Plan n l u
  a : ℕ
  b : ℕ
  ab : a < b
  top : b ≤ n+1
  start : w n/9 ≤ K n l u a ∧ K n l u a ≤ w n/7
  finish : w n/9 ≤ K n l u (n+1)-K n l u b ∧ K n l u (n+1)-K n l u b ≤ w n/7

lemma Plan.window (p : Plan n l u) : Nonempty (Window n l u) := by
  have hw := w_pos n
  have he := p.K_end.1
  obtain ⟨a,ha,ha1,ha2⟩ := p.cross (show 0 < w n/8 by linarith) (by linarith)
  obtain ⟨b,hb,hb1,hb2⟩ := p.cross (show 0 < K n l u (n+1)-w n/8 by linarith) (by linarith)
  have hab : a < b := by
    by_contra! h
    linarith [p.K_mono h ha]
  exact ⟨p,a,b,hab,hb,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

namespace Window

variable (q : Window n l u)

def Z (_q : Window n l u) : ℝ := ⌊K n l u (n+1)/2⌋

def slope : ℝ := (q.Z - K n l u q.a)/(K n l u q.b - K n l u q.a)

def line (i : ℕ) := K n l u q.a + q.slope * (K n l u i - K n l u q.a)

def P (i : ℕ) : ℝ :=
  if i < q.a then K n l u i else if q.b < i then q.Z else ⌊q.line i⌋

def Q (i : ℕ) := K n l u i - q.P i

def G (i : ℕ) := min (q.Q i) (w n - q.Z)

def H (i : ℕ) := q.Q i - q.G i

lemma Z_grid : Grid q.Z := ⟨_,rfl⟩

lemma half : 2*q.Z ≤ K n l u (n+1) ∧ K n l u (n+1) ≤ 2*q.Z+1 := by
  have hz : K n l u (n+1) < 2*q.Z+2 := by
    unfold Z
    linarith only [Int.lt_floor_add_one (K n l u (n+1)/2)]
  have hg := (q.plan.K_grid (n+1)).gap
    (((Grid.nat 2).mul q.Z_grid).add (Grid.nat 2)) (by push_cast; exact hz)
  push_cast at hg
  refine ⟨?_,by linarith⟩
  unfold Z
  linarith only [Int.floor_le (K n l u (n+1)/2)]

lemma Z_bounds : q.Z ≤ w n ∧ K n l u (n+1)-q.Z ≤ w n := by
  have he := q.plan.K_end.2
  have hh := (q.plan.K_grid (n+1)).gap ((Grid.nat 2).mul (Grid.nat (M n)))
    (by push_cast; exact he)
  change _ ≤ (↑(2:ℕ):ℝ)*w n at hh
  push_cast at hh
  constructor <;> linarith [q.half.1,q.half.2]

lemma span : 0 < K n l u q.b - K n l u q.a := by
  linarith only [w_pos n, q.start.2,q.finish.2,q.plan.K_end.1]

lemma slope_bounds : 1/4 ≤ q.slope ∧ q.slope ≤ 3/4 := by
  rw [slope,le_div_iff₀ q.span,div_le_iff₀ q.span]
  constructor <;> linarith only [q.half.1,q.half.2,q.plan.K_end.1,q.start.1,q.start.2,
    q.finish.1,q.finish.2,q.plan.big.w_large]

lemma line_start : q.line q.a = K n l u q.a := by simp [line]
lemma line_end : q.line q.b = q.Z := by
  rw [line,slope,div_mul_cancel₀ _ q.span.ne']
  ring

lemma P_middle (ha : q.a ≤ i) (hb : i ≤ q.b) : q.P i = ⌊q.line i⌋ := by
  rw [P,if_neg (by omega : ¬ i < q.a),if_neg (by omega : ¬ q.b < i)]

lemma P_early (hi : i ≤ q.a) : q.P i = K n l u i := by
  rcases hi.eq_or_lt with e|lt
  · subst i
    rw [q.P_middle le_rfl q.ab.le,q.line_start,(q.plan.K_grid _).round]
  · exact if_pos lt

lemma P_late (hi : q.b ≤ i) : q.P i = q.Z := by
  rcases hi.eq_or_lt with e|lt
  · subst i
    rw [q.P_middle q.ab.le le_rfl,q.line_end,q.Z_grid.round]
  · rw [P,if_neg (by have := q.ab; omega : ¬ i < q.a),if_pos lt]

lemma P_start : q.P 0 = 0 := by rw [q.P_early (Nat.zero_le _),q.plan.K_start]

lemma P_end : q.P (n+1) = q.Z := q.P_late q.top

lemma Q_start : q.Q 0 = 0 := by rw [Q, q.plan.K_start,q.P_start,sub_zero]

lemma Q_end : q.Q (n+1) = K n l u (n+1) - q.Z := by rw [Q,q.P_end]

lemma G_start : q.G 0 = 0 := by rw [G, q.Q_start,min_eq_left (sub_nonneg.mpr q.Z_bounds.1)]

lemma G_end : q.G (n+1) = w n - q.Z := by
  rw [G,q.Q_end,min_eq_right (by linarith only [q.plan.K_end.1] :
    w n - q.Z ≤ K n l u (n+1) - q.Z)]

lemma P_grid (i : ℕ) : Grid (q.P i) := by
  unfold P
  split
  · exact q.plan.K_grid _
  split
  · exact q.Z_grid
  · exact ⟨_,rfl⟩

lemma Q_grid (i : ℕ) : Grid (q.Q i) := (q.plan.K_grid i).sub (q.P_grid i)

lemma G_grid (i : ℕ) : Grid (q.G i) := (q.Q_grid i).min ((Grid.nat (M n)).sub q.Z_grid)

end Window
end Furedi.U
