import UPhase

/-! Integral two-piece ramp. R is the mass still to be assigned after a
cut in the list of positions. Consecutive differences D give positions. -/
noncomputable section
namespace Furedi.U
variable [Target]

def R (v u a h y : ℝ) : ℝ :=
  if y ≤ h then 0 else if v-h ≤ y then y-u else ⌊a*y⌋

def D (v u a h y : ℝ) : ℝ := R v u a h y - R v u a h (y-v)

/-- Agreement with the first linear piece up to the stated tolerance. -/
def CloseR (v u a h y b : ℝ) : Prop :=
  0 ≤ y → y ≤ v → |R v u a h y - a*y| ≤ b

def CloseD (v u a h y b : ℝ) : Prop :=
  CloseR v u a h y b ∧ CloseR v u a h (y-v) b

structure Shape (v u a : ℝ) : Prop where
  pos : 0 < v
  lo : v/8 ≤ u
  hi : u ≤ 7*v/8
  bal : a*v = v-u

structure Cut (v h : ℝ) : Prop where
  lo : 0 ≤ h
  hi : h ≤ v/10^6

variable {n : ℕ} {v u a h h' y z b b' : ℝ}

lemma Offset.shape (hu : Offset n u) : Shape (w n) u ((w n-u)/w n) :=
  ⟨w_pos n, hu.lo, hu.hi, div_mul_cancel₀ _ (w_pos n).ne'⟩

lemma Big.cut (hn : Big n) (j : ℕ) : Cut (w n) (band n j) :=
  ⟨(hn.band_abs j).1, hn.band_small j⟩

omit [Target] in
lemma Shape.slope (s : Shape v u a) : 1/8 ≤ a ∧ a ≤ 7/8 := by
  constructor
  · apply le_of_mul_le_mul_right _ s.pos
    linarith only [s.bal, s.hi]
  · apply le_of_mul_le_mul_right _ s.pos
    linarith only [s.bal, s.lo]

omit [Target] in
lemma Shape.lines (s : Shape v u a) (hy : 0 ≤ y) :
    y/8 ≤ a*y ∧ a*y ≤ 7*y/8 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right s.slope.1 hy]
  · linarith only [mul_le_mul_of_nonneg_right s.slope.2 hy]

omit [Target] in
lemma R_zero (u a : ℝ) (c : Cut v h) (hy : y ≤ 0) : R v u a h y = 0 :=
  if_pos (hy.trans c.lo)

omit [Target] in
lemma R_top (u a : ℝ) (hv : 0 < v) (c : Cut v h) (hy : v ≤ y) : R v u a h y = y-u := by
  rw [R, if_neg (by linarith [c.hi] : ¬y ≤ h), if_pos (by linarith [c.lo] : v-h ≤ y)]

omit [Target] in
lemma R_le (s : Shape v u a) (h : ℝ) (hy : 0 ≤ y) : R v u a h y ≤ y := by
  unfold R
  split
  · exact hy
  split
  · linarith [s.lo,s.pos]
  · linarith [Int.floor_le (a*y), (s.lines hy).2]

omit [Target] in
lemma R_nonneg (s : Shape v u a) (c : Cut v h) (y : ℝ) : 0 ≤ R v u a h y := by
  unfold R
  split
  · exact le_rfl
  next hy =>
    split
    · linarith [c.hi,s.pos,s.hi]
    · have hp : 0 ≤ a*y := by linarith [(s.lines (by linarith [c.lo] : 0 ≤ y)).1, c.lo]
      exact Int.cast_nonneg.mpr (Int.floor_nonneg.mpr hp)

omit [Target] in
lemma D_zero (u a : ℝ) (hv : 0 < v) (c : Cut v h) (hy : y ≤ 0) :
    D v u a h y = 0 := by
  rw [D, R_zero u a c hy, R_zero u a c (by linarith : y-v ≤ 0), sub_zero]

omit [Target] in
lemma D_top (u a : ℝ) (hv : 0 < v) (c : Cut v h) (hy : 2*v ≤ y) :
    D v u a h y = v := by
  rw [D, R_top u a hv c (by linarith : v ≤ y), R_top u a hv c (by linarith : v ≤ y-v)]
  ring

omit [Target] in
lemma D_low (u a : ℝ) (c : Cut v h) (hy : y ≤ v) :
    D v u a h y = R v u a h y := by rw [D, R_zero u a c (by linarith : y-v ≤ 0), sub_zero]

omit [Target] in
lemma D_high (u a : ℝ) (hv : 0 < v) (c : Cut v h) (hy : v ≤ y) :
    D v u a h y = y-u - R v u a h (y-v) := by rw [D, R_top u a hv c hy]

omit [Target] in
lemma closeR (s : Shape v u a) (c : Cut v h) (y : ℝ) : CloseR v u a h y (h+1) := by
  intro hl hr
  obtain ⟨h1,h2⟩ := s.lines hl
  obtain ⟨h3,h4⟩ := s.lines (by linarith : 0 ≤ v-y)
  unfold R
  split
  · exact abs_le.mpr ⟨by linarith [c.lo],by linarith [c.lo]⟩
  split
  · exact abs_le.mpr ⟨by linarith [s.bal,c.lo], by linarith [s.bal,c.lo]⟩
  · exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a*y), c.lo],
      by linarith [Int.floor_le (a*y), c.lo]⟩

omit [Target] in
lemma closeD (s : Shape v u a) (c : Cut v h) (y : ℝ) : CloseD v u a h y (h+1) :=
  ⟨closeR s c _, closeR s c _⟩

omit [Target] in
lemma exactR (u a : ℝ) (hv : 0 < v) (c : Cut v h) (hy : Apart v y) (hy' : Apart v (y-v)) :
    CloseR v u a h y 1 := by
  intro hl hr
  have ha : v/16 ≤ y := hy.resolve_left (by linarith)
  have hb : y-v ≤ -v/16 := hy'.resolve_right (by linarith)
  rw [R, if_neg (by linarith [c.hi] : ¬y ≤ h), if_neg (by linarith [c.hi] : ¬v-h ≤ y)]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a*y)], by linarith [Int.floor_le (a*y)]⟩

omit [Target] in
lemma CloseR.weaken (hR : CloseR v u a h y b) (hb : b ≤ b') :
    CloseR v u a h y b' := fun hl hr => (hR hl hr).trans hb

omit [Target] in
lemma CloseD.weaken (hD : CloseD v u a h y b) (hb : b ≤ b') :
    CloseD v u a h y b' := ⟨hD.1.weaken hb, hD.2.weaken hb⟩

omit [Target] in
lemma R_rise (s : Shape v u a) (c : Cut v h) (c' : Cut v h')
    (e : CloseR v u a h y b) (e' : CloseR v u a h' z b')
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hy : 0 ≤ y) (hyz : y ≤ z) :
    (z-y)/8 - (b+b') ≤ R v u a h' z - R v u a h y := by
  by_cases h1 : z ≤ v
  · have ey := abs_le.mp (e hy (by linarith))
    have ez := abs_le.mp (e' (by linarith) h1)
    linarith only [ey.2,ez.1,(s.lines (by linarith : 0 ≤ z-y)).1]
  rw [R_top u a s.pos c' (by linarith : v ≤ z)]
  by_cases h2 : y ≤ v
  · have ey := abs_le.mp (e hy h2)
    linarith only [ey.2,h1,hb',s.bal,(s.lines (by linarith : 0 ≤ v-y)).1]
  rw [R_top u a s.pos c (by linarith : v ≤ y)]
  linarith

omit [Target] in
lemma D_rise (s : Shape v u a) (c : Cut v h) (c' : Cut v h')
    (e : CloseD v u a h y b) (e' : CloseD v u a h' z b')
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 2*v) :
    (z-y)/8 - (b+b') ≤ D v u a h' z - D v u a h y := by
  by_cases h1 : z ≤ v
  · rw [D_low u a c' h1,D_low u a c (hyz.trans h1)]
    exact R_rise s c c' e.1 e'.1 hb hb' hy hyz
  rw [D_high u a s.pos c' (by linarith : v ≤ z)]
  have ez := abs_le.mp (e'.2 (by linarith) (by linarith))
  by_cases h2 : y ≤ v
  · rw [D_low u a c h2]
    have ey := abs_le.mp (e.1 hy h2)
    linarith only [ey.2,ez.2,s.bal,(s.lines (by linarith : 0 ≤ v-y)).1,
      (s.lines (by linarith : 0 ≤ z-v)).2]
  rw [D_high u a s.pos c (by linarith : v ≤ y)]
  have ey := abs_le.mp (e.2 (by linarith) (by linarith))
  linarith only [ey.1,ez.2,(s.lines (by linarith : 0 ≤ z-y)).2]

end Furedi.U
