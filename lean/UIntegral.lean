import UIncrements

/-! Exact monotonicity of the rounded transition near a full rank.
A prescribed number of chains can exceed the rank size by just one.
The numerical gap bound for the middle binomial coefficient would not suffice. -/
namespace Furedi.U
noncomputable section

variable {v u a h h' y z : ℝ}

lemma clear_floor (hv : 0 < v) (c : Cut v h) (hlo : 0 ≤ y)
    (hhi : y ≤ v) (p : Apart v y) (q : Apart v (y-v)) :
    R v u a h y = (⌊a*y⌋:ℝ) := by
  have h1 := p.resolve_left (by linarith)
  have h2 := q.resolve_right (by linarith)
  rw [R, if_neg (by linarith [c.hi] : ¬y ≤ h), if_neg (by linarith [c.hi] : ¬v-h ≤ y)]

lemma exact_rise (s : Shape v u a) (c : Cut v h) (c' : Cut v h')
    (py : Apart v y) (qy : Apart v (y-v)) (ry : Apart v (y-v-v))
    (pz : Apart v z) (qz : Apart v (z-v)) (rz : Apart v (z-v-v))
    (hl : 0 ≤ y) (hr : z ≤ 2*v) (hyz : y ≤ z) (hz : z-y < v/16)
    (grid : Grid (z-y)) :
    D v u a h y ≤ D v u a h' z := by
  rcases qy with q | q
  · have hy : y ≤ v := by linarith [s.pos]
    have hz' : z ≤ v := by linarith
    rw [D_low _ _ c hy,D_low _ _ c' hz',
      clear_floor s.pos c hl hy py (Or.inl q),
      clear_floor s.pos c' (hl.trans hyz) hz' pz qz]
    exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hyz
      (by linarith [s.slope.1])))
  · have hy : v ≤ y := by linarith [s.pos]
    have hz' := hy.trans hyz
    rw [D_high _ _ s.pos c hy,D_high _ _ s.pos c' hz',
      clear_floor s.pos c (by linarith) (by linarith) (Or.inr q) ry,
      clear_floor s.pos c' (by linarith) (by linarith) qz rz]
    obtain ⟨k,hk⟩ := grid
    have ha : a*(z-v) ≤ a*(y-v) + (k:ℝ) := by
      linarith only [hk,mul_le_mul_of_nonneg_right
        (show a ≤ 1 by linarith [s.slope.2]) (sub_nonneg.mpr hyz)]
    have hb := Int.floor_mono ha
    rw [Int.floor_add_intCast] at hb
    have hc := Int.cast_le (R:=ℝ) |>.mpr hb
    rw [Int.cast_add] at hc
    linarith

end
end Furedi.U
