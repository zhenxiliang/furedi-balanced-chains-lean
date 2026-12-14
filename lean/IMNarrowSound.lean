import IMNarrowPrefix
import MIHits

/-! Use the checked brackets in the quantile tables. In particular,
the high column bound cancels the common low-turn population. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}
namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b) (ha : 1 ≤ a)
    {c : Bracket} (hc : Encloses h a b c) {V : ℕ → Adjust} (v : F.Adjusted V)
    {e : Ends} (he : A.checkEnds c V e)

include F hc v he

lemma narrow_low : (A.narrow c V e).low.Sound n q h F.sorted.axes.lowRod F.sorted.axes.lowGoal := by
  have ht := F.tall
  have hw := F.wide
  have ql := hc.center
  have z := hc.last
  simp only [Model.checkEnds,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨⟨⟨g,_⟩,e₁⟩,_⟩ := he
  constructor
  · intro k hk
    change k ≤ c.ah at hk
    exact F.lowN hc v (by omega)
  · intro k hk
    change k ≤ e.low at hk
    rw [F.sorted.low_goal]
    exact (F.net hc v (by omega)).least (F.lowPopulation hc v)
  · exact F.lowPopulation hc v
  · change before F.sorted.axes.lowGoal (c.al+1) = 0
    rw [F.sorted.low_goal,F.firstEmpty (by have := hc.left;omega),min_eq_left (Nat.zero_le _)]
  · change before F.sorted.axes.lowGoal (e.low+1) = _
    rw [F.sorted.low_goal,← F.sorted.axes.low_total]
    rcases e₁ with p|p
    · rw [F.lastFull (by have := hc.right;omega)]
      have t := F.sorted.rows_prefix (q+2)
      rw [F.sorted.paid.balance F.sorted.mid F.sorted.setup] at t
      apply min_eq_right
      exact (Nat.le_add_right _ _).trans_eq t
    exact min_eq_right ((F.lowPopulation hc v).compare (F.net hc v (by omega)) p)
  right
  change before F.sorted.axes.lowRod (c.ah+1) = _
  symm
  apply before_pad _ (by omega)
  intro i hi
  change (Reserve.middle h).lowRows F.base.book a i = 0
  rw [Reserve.lowRows,if_neg (by have := hc.low;omega)]

lemma narrow_high : (A.narrow c V e).high.Sound n q h F.sorted.axes.highRod F.sorted.axes.highGoal := by
  have ht := F.tall
  have z := hc.last
  simp only [Model.checkEnds,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨⟨⟨_,g⟩,_⟩,e₂⟩ := he
  constructor
  · intro k hk
    exact F.highN hc v hk
  · intro k hk
    change k ≤ c.bh at hk
    exact F.adjustedHigh hc v (by omega)
  · exact F.highPopulation hc v
  · change before F.sorted.axes.highGoal e.high = 0
    rw [F.sorted.high_goal]
    rcases e₂ with p|p
    · rw [F.firstEmpty (by have := hc.left;omega),Nat.zero_sub]
    exact Nat.sub_eq_zero_of_le
      ((F.net hc v (by omega)).compare (F.lowPopulation hc v) p)
  · change before F.sorted.axes.highGoal (c.bh+1) = _
    rw [F.sorted.high_goal,F.lastFull (by have := hc.right;omega),F.sorted.high_goal]
  exact .inl rfl

lemma narrow_sound (fit : A.fits) : (A.narrow c V e).Sound F.sorted.axes :=
  ⟨F.narrow_low hc v he,F.narrow_high hc v he,
    fun _ _ => F.toContext.additions _,fun _ h => F.toContext.extras fit h⟩

end Frame

theorem narrow_sound (s : Sizing n m q h X) (B : Base n m q h X long)
    (hh : h < 400) (u : Bounds n m h X L U R D p)
    (ok : review h long L U R D p) (ck : narrowTest h long L U R D p) :
    ∃ F : Flow (Reserve.middle h) B.book, ∃ Z : Axes F, (narrowTable h long L U R D p).Sound Z := by
  let A : Model h long := ⟨R,D,p⟩
  let E : Context n m q h X L U long A := ⟨s,B,hh,u⟩
  rw [review,Bool.and_eq_true] at ok
  have e : A.reviewWith (adjust h (2*L-1) (2*U-1)) := by
    rw [← funext (fastAdjust_eq h (2*L-1) (2*U-1))]
    exact ok.2
  have dom := E.domain (of_decide_eq_true ok.1)
  obtain ⟨x,y,hx,a,b,c,H⟩ := E.prepared dom e
  let F : Frame n m q h X L U long A x y := ⟨E,a,b,c,H⟩
  have hV : F.Adjusted (fastAdjustSum h (2*L-1) (2*U-1)) := by
    rw [funext (fastAdjustSum_eq _ _ _)]
    exact F.adjusted dom
  have d : A.withBrackets A.bracket (fastAdjustSum h (2*L-1) (2*U-1)) := ck
  rw [Model.withBrackets,Bool.and_eq_true] at d
  exact ⟨H.flow,H.axes,F.narrow_sound (F.enclosed hx d.1) hV d.2 ((Bool.and_eq_true _ _).mp e).2⟩

def brief (h : ℕ) (phase : Bool) (L U boxes x y z : ℕ) : Bool :=
  let R := curve L U
  let D := grad L U
  let p := remainder h L U phase
  narrowTest h phase L U R D p && (narrowTable h phase L U R D p).hinted h
    (2*L-1) (2*U-1) boxes x y z

theorem brief_leaf (h : ℕ) (phase : Bool) (L U boxes x y z : ℕ)
    (t : admissible h phase L U) (ok : brief h phase L U boxes x y z) :
    Meets h phase L U := by
  intro n m q X s D hh a b
  rw [brief,Bool.and_eq_true] at ok
  obtain ⟨F,A,C⟩ := narrow_sound s D hh (inputs s D a b) t ok.1
  have l : 1 ≤ L := of_decide_eq_true ((Bool.and_eq_true _ _).mp t).1
  exact C.hinted_central (domain s (by omega) l a b) s ok.2

end Furedi.Outer.Design.Middle
