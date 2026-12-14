import UGrowth

/-! Cumulative schedule with l full positions followed by a single remainder.
The total number of positions per chain is l+1 or l+2. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

def Grid (y : ℝ) := ∃ z : ℤ, y = z

variable {v u y z : ℝ} {n i j d l : ℕ}

omit [Target] in
lemma Grid.nat (b : ℕ) : Grid b := ⟨b, by simp⟩
omit [Target] in
lemma Grid.zero : Grid 0 := ⟨0, by simp⟩
omit [Target] in
lemma Grid.add (hy : Grid y) (hz : Grid z) : Grid (y+z) := by
  obtain ⟨i,rfl⟩ := hy
  obtain ⟨j,rfl⟩ := hz
  exact ⟨i+j,by simp⟩
omit [Target] in
lemma Grid.sub (hy : Grid y) (hz : Grid z) : Grid (y-z) := by
  obtain ⟨i,rfl⟩ := hy
  obtain ⟨j,rfl⟩ := hz
  exact ⟨i-j,by simp⟩
omit [Target] in
lemma Grid.mul (hy : Grid y) (hz : Grid z) : Grid (y*z) := by
  obtain ⟨i,rfl⟩ := hy
  obtain ⟨j,rfl⟩ := hz
  exact ⟨i*j,by simp⟩
omit [Target] in
lemma Grid.min (hy : Grid y) (hz : Grid z) : Grid (min y z) := by
  rcases min_choice y z with e|e
  · rwa [e]
  · rwa [e]
omit [Target] in
lemma Grid.floor (hy : Grid y) (hn : 0 ≤ y) : (⌊y⌋₊ : ℝ) = y := by
  obtain ⟨i,rfl⟩ := hy
  have hi : 0 ≤ i := Int.cast_nonneg.mp hn
  have he : (i:ℝ) = ↑i.toNat := by exact_mod_cast (Int.toNat_of_nonneg hi).symm
  rw [he,Nat.floor_natCast]

omit [Target] in
lemma S_grid (n i : ℕ) : Grid (S n i) := by
  induction i with
  | zero => rw [S_zero]; exact Grid.zero
  | succ i ih => rw [S_add]; exact ih.add (Grid.nat _)

omit [Target] in
lemma R_grid (hu : Grid u) (hy : Grid y) (v a h : ℝ) : Grid (R v u a h y) := by
  unfold R
  split
  · exact Grid.zero
  split
  · exact hy.sub hu
  · exact ⟨_, rfl⟩

structure Plan (n l : ℕ) (u : ℝ) : Prop where
  big : Big n
  off : Offset n u
  one : 1 ≤ l
  lower : ((l:ℝ)+1)*w n ≤ S n (n+1)
  upper : S n (n+1) < ((l:ℝ)+2)*w n

lemma Big.plan (hn : Big n) (mass : 2 * M n ≤ 2^n) : ∃ l u, Plan n l u := by
  have hw : 0 < M n := M_pos n
  let k := 2^n / M n
  have h1 : k*M n ≤ 2^n := Nat.div_mul_le_self _ _
  have h2 : 2^n < (k+1)*M n := Nat.lt_mul_div_succ _ hw
    |>.trans_eq (Nat.mul_comm _ _)
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hw).mpr mass
  obtain ⟨u,hu⟩ := hn.offset
  refine ⟨k-1,u,hn,hu,by omega,?_,?_⟩
  · rw [S_total,w]
    exact_mod_cast (show (k-1+1)*M n ≤ 2^n by rw [show k-1+1=k by omega]; exact h1)
  · rw [S_total,w]
    exact_mod_cast (show 2^n < (k-1+2)*M n by rw [show k-1+2=k+1 by omega]; exact h2)

def rate (n : ℕ) (u : ℝ) := (w n-u)/w n

def arg (n : ℕ) (u : ℝ) (i d : ℕ) := S n i + u - d*w n

def rem (n : ℕ) (u : ℝ) (i d : ℕ) :=
  if d = 0 then S n i else R (w n) u (rate n u) (band n i) (arg n u i d)

def F (n : ℕ) (u : ℝ) (i d : ℕ) := rem n u i d - rem n u i (d+1)
def A (n : ℕ) (u : ℝ) (j d : ℕ) := F n u (j+1) d - F n u j d
def K (n l : ℕ) (u : ℝ) (i : ℕ) := rem n u i l
def Δ (f : ℕ → ℝ) (j : ℕ) := f (j+1) - f j

lemma arg_rank (n : ℕ) (u : ℝ) (j d : ℕ) :
    arg n u (j+1) d = arg n u j d + x n j := by
  unfold arg
  rw [S_add]
  ring

lemma arg_pos (n : ℕ) (u : ℝ) (i d : ℕ) :
    arg n u i (d+1) = arg n u i d - w n := by
  unfold arg
  push_cast
  ring

lemma Plan.shape (p : Plan n l u) : Shape (w n) u (rate n u) := p.off.shape

lemma rem_zero (n : ℕ) (u : ℝ) (i : ℕ) : rem n u i 0 = S n i := if_pos rfl

lemma rem_succ (n : ℕ) (u : ℝ) (i d : ℕ) :
    rem n u i (d+1) = R (w n) u (rate n u) (band n i) (arg n u i (d+1)) :=
  if_neg (by omega)

lemma Plan.K_eq (p : Plan n l u) (i : ℕ) :
    K n l u i = R (w n) u (rate n u) (band n i) (arg n u i l) :=
  if_neg (by have := p.one; omega)

lemma Plan.F_eq (p : Plan n l u) (hd : 0 < d ∨ w n ≤ arg n u i d) :
    F n u i d = D (w n) u (rate n u) (band n i) (arg n u i d) := by
  rw [F, rem_succ, arg_pos, D]
  congr 1
  by_cases he : d = 0
  · rw [R_top u _ (w_pos n) (p.big.cut i) (hd.resolve_left (by omega)), he, rem_zero]
    simp [arg]
  · exact if_neg he

lemma Plan.rem_grid (p : Plan n l u) (i d : ℕ) : Grid (rem n u i d) := by
  obtain ⟨r,hr⟩ := p.off.integral
  have hu : Grid u := hr.symm ▸ Grid.nat r
  unfold rem
  split
  · exact S_grid _ _
  · exact R_grid hu (((S_grid n i).add hu).sub ((Grid.nat d).mul (Grid.nat (M n)))) _ _ _

lemma Plan.F_grid (p : Plan n l u) (i d : ℕ) : Grid (F n u i d) :=
  (p.rem_grid i d).sub (p.rem_grid i (d+1))

lemma Plan.K_grid (p : Plan n l u) (i : ℕ) : Grid (K n l u i) := p.rem_grid i l

lemma Plan.front (p : Plan n l u) (hi : S n i ≤ w n/1000) (d : ℕ) :
    rem n u i (d+1) = 0 := by
  rw [rem_succ]
  apply R_zero _ _ (p.big.cut i)
  unfold arg
  push_cast
  linarith only [hi,p.off.hi,w_pos n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (w_pos n).le]

lemma Plan.back (p : Plan n l u) (hi : S n (n+1) - S n i ≤ w n/1000) (hd : d ≤ l) :
    rem n u i d = S n i - d*w n := by
  by_cases he : d = 0
  · rw [he,rem_zero]; simp
  have harg : w n ≤ arg n u i d := by
    unfold arg
    linarith only [hi,p.lower,p.off.lo,w_pos n,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (d:ℝ) ≤ l) (w_pos n).le]
  rw [rem, if_neg he,R_top u _ (w_pos n) (p.big.cut i) harg]
  unfold arg
  ring

lemma Plan.F_front (p : Plan n l u) (hi : S n i ≤ w n/1000) (d : ℕ) :
    F n u i d = if d = 0 then S n i else 0 := by
  rw [F,p.front hi,sub_zero]
  cases d with
  | zero => exact rem_zero n u i
  | succ d => exact p.front hi d

lemma Plan.F_back (p : Plan n l u) (hi : S n (n+1) - S n i ≤ w n/1000) (hd : d < l) :
    F n u i d = w n := by
  rw [F,p.back hi hd.le,p.back hi hd]
  push_cast
  ring

lemma Plan.K_front (p : Plan n l u) (hi : S n i ≤ w n/1000) : K n l u i = 0 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := p.one; omega : l ≠ 0)
  unfold K
  rw [hd,p.front hi]

lemma Plan.K_back (p : Plan n l u) (hi : S n (n+1) - S n i ≤ w n/1000) :
    K n l u i = S n i - l*w n := p.back hi le_rfl

lemma Plan.F_start (p : Plan n l u) (d : ℕ) : F n u 0 d = 0 := by
  rw [p.F_front (by rw [S_zero]; linarith [w_pos n]), S_zero,ite_self]

lemma Plan.F_end (p : Plan n l u) (hd : d < l) : F n u (n+1) d = w n :=
  p.F_back (by linarith [w_pos n]) hd

lemma Plan.K_start (p : Plan n l u) : K n l u 0 = 0 :=
  p.K_front (by rw [S_zero]; linarith [w_pos n])

lemma Plan.K_end (p : Plan n l u) :
    w n ≤ K n l u (n+1) ∧ K n l u (n+1) < 2*w n := by
  rw [p.K_back (by linarith [w_pos n])]
  constructor <;> linarith only [p.lower,p.upper]

lemma Plan.K_nn (p : Plan n l u) (i : ℕ) : 0 ≤ K n l u i := by
  rw [p.K_eq]
  exact R_nonneg p.shape (p.big.cut i) _

end Furedi.U
