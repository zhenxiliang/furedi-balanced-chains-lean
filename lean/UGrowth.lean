import URamp

/-! Each positive first difference is at least the prescribed density.
A cut right at an endpoint can be absorbed into its neighbour. -/
noncomputable section
namespace Furedi.U
variable [Target]

def Chunk (t y : ℝ) := y = 0 ∨ t ≤ y

structure Step (v r h h' t : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ v
  dense : 1 ≤ t
  lo : 20*t ≤ h
  lo' : 20*t ≤ h'
  hi : h ≤ r/10^6
  hi' : h' ≤ r/10^6

variable {n j : ℕ} {v u a h h' y z r t : ℝ}

lemma Big.step (hn : Big n) (hj : j ≤ n) (hm : Middle n j) :
    Step (w n) (x n j) (band n j) (band n (j+1)) (eta n * x n j) := by
  obtain ⟨hl, hr⟩ := hn.band_lo j
  obtain ⟨hu, hv⟩ := hn.band_hi hm
  exact ⟨x_pos hj,x_le n j,by linarith [hn.mid_size hm],by linarith,by linarith,hu,hv⟩

omit [Target] in
lemma Step.cut (p : Step v r h h' t) : Cut v h :=
  ⟨by linarith [p.dense,p.lo], by linarith [p.le,p.hi]⟩
omit [Target] in
lemma Step.cut' (p : Step v r h h' t) : Cut v h' :=
  ⟨by linarith [p.dense,p.lo'], by linarith [p.le,p.hi']⟩
omit [Target] in
lemma Step.small (p : Step v r h h' t) : t ≤ r / 10^6 := by linarith [p.dense,p.lo,p.hi]
omit [Target] in
lemma Step.budget (p : Step v r h h' t) : r/10 ≤ r/8 - (h+1 + (h'+1)) := by
  linarith [p.lo,p.hi,p.hi',p.dense,p.pos]

omit [Target] in
lemma Chunk.nn (hc : Chunk t y) (ht : 0 ≤ t) : 0 ≤ y :=
  hc.elim (fun e => e.ge) ht.trans

omit [Target] in
lemma Chunk.positive (hc : Chunk t y) (hy : 0 < y) : t ≤ y := hc.resolve_left hy.ne'

omit [Target] in
lemma R_edge (s : Shape v u a) (c : Cut v h) (ht : 1 ≤ t) (hb : 20*t ≤ h) (y : ℝ) :
    Chunk t (R v u a h y) := by
  unfold R
  split
  · left; rfl
  next hy =>
    right
    split
    · linarith [c.hi, s.hi]
    · linarith [Int.lt_floor_add_one (a*y), (s.lines (by linarith : 0 ≤ y)).1]

omit [Target] in
lemma T_edge (s : Shape v u a) (c : Cut v h) (ht : 1 ≤ t) (hb : 20*t ≤ h)
    (_hy : y ≤ v) : Chunk t (u - (y - R v u a h y)) := by
  unfold R
  split
  · right; linarith [c.hi, s.lo]
  split
  · left; ring
  · right
    linarith [Int.lt_floor_add_one (a*y), (s.lines (by linarith : 0 ≤ v-y)).2, s.bal]

omit [Target] in
lemma R_increment_large (s : Shape v u a) (p : Step v r h h' t) (hy : 0 ≤ y) :
    r/10 ≤ R v u a h' (y+r) - R v u a h y := by
  have hh := p.cut.lo
  have hh' := p.cut'.lo
  have hr := R_rise s p.cut p.cut' (closeR s p.cut y) (closeR s p.cut' (y+r))
    (by linarith) (by linarith) hy (by linarith [p.pos])
  linarith only [p.budget, hr]

omit [Target] in
lemma R_increment (s : Shape v u a) (p : Step v r h h' t) (y : ℝ) :
    Chunk t (R v u a h' (y+r) - R v u a h y) := by
  rcases le_total y 0 with hy|hy
  · rw [R_zero u a p.cut hy, sub_zero]
    exact R_edge s p.cut' p.dense p.lo' _
  · right; linarith [R_increment_large s p hy,p.small,p.pos]

omit [Target] in
lemma D_increment (s : Shape v u a) (p : Step v r h h' t) (y : ℝ) :
    Chunk t (D v u a h' (y+r) - D v u a h y) := by
  by_cases hy : y ≤ 0
  · rw [D_zero u a s.pos p.cut hy, sub_zero,
      D_low u a p.cut' (by linarith [p.le] : y+r ≤ v)]
    exact R_edge s p.cut' p.dense p.lo' _
  by_cases hz : 2*v ≤ y+r
  · rw [D_top u a s.pos p.cut' hz]
    by_cases hy' : 2*v ≤ y
    · rw [D_top u a s.pos p.cut hy', sub_self]
      left; rfl
    rw [D_high u a s.pos p.cut (by linarith [p.le] : v ≤ y),
      show v - (y-u - R v u a h (y-v)) = u - ((y-v)- R v u a h (y-v)) by ring]
    exact T_edge s p.cut p.dense p.lo (by linarith)
  have hh := p.cut.lo
  have hh' := p.cut'.lo
  have hd := D_rise s p.cut p.cut' (closeD s p.cut y) (closeD s p.cut' (y+r))
    (by linarith) (by linarith) (by linarith) (by linarith [p.pos]) (by linarith)
  right
  linarith only [p.budget, hd, p.small,p.pos]

omit [Target] in
lemma T_increment (s : Shape v u a) (p : Step v r h h' t) (y : ℝ) :
    Chunk t (r - (R v u a h' (y+r) - R v u a h y)) := by
  by_cases hz : v ≤ y+r
  · rw [R_top u a s.pos p.cut' hz]
    by_cases hy : v ≤ y
    · rw [R_top u a s.pos p.cut hy]
      left; ring
    rw [show r - (y+r-u-R v u a h y) = u-(y-R v u a h y) by ring]
    exact T_edge s p.cut p.dense p.lo (by linarith)
  right
  by_cases hz' : y+r ≤ 0
  · rw [R_zero u a p.cut' hz',R_zero u a p.cut (by linarith [p.pos] : y ≤ 0)]
    linarith [p.small,p.pos]
  have e' := abs_le.mp (closeR s p.cut' (y+r) (by linarith) (by linarith))
  by_cases hy : y ≤ 0
  · rw [R_zero u a p.cut hy]
    have ha := (s.lines (by linarith : 0 ≤ y+r)).2
    linarith only [p.budget, e'.2, ha, hy, p.cut.lo, p.small, p.pos]
  have e := abs_le.mp (closeR s p.cut y (by linarith) (by linarith [p.pos]))
  linarith only [e.1,e'.2,(s.lines p.pos.le).2,p.budget,p.small,p.pos]

omit [Target] in
lemma D_bounds (s : Shape v u a) (c : Cut v h) (ht : 1 ≤ t) (hb : 20*t ≤ h)
    (y : ℝ) : 0 ≤ D v u a h y ∧ D v u a h y ≤ v := by
  by_cases hy : y ≤ v
  · rw [D_low u a c hy]
    refine ⟨R_nonneg s c _,?_⟩
    rcases le_total y 0 with hl|hl
    · rw [R_zero u a c hl]; exact s.pos.le
    · exact (R_le s h hl).trans hy
  by_cases hz : 2*v ≤ y
  · rw [D_top u a s.pos c hz]; exact ⟨s.pos.le, le_rfl⟩
  rw [D_high u a s.pos c (by linarith : v ≤ y)]
  refine ⟨by linarith [R_le s h (by linarith : 0 ≤ y-v),s.hi,s.pos], ?_⟩
  linarith [(T_edge s c ht hb (by linarith : y-v ≤ v)).nn (by linarith)]

end Furedi.U
