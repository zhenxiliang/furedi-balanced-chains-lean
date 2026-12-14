import IMCaps
import RWFast

/-!
# Soundness of each middle-height interval

All four monotone axes and the supplemental counts are validated
against the actual integral flow. The requested inclusion matching
of the two middle ranks is carried through the final assembly.
-/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}
namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b) {V : ℕ → Adjust} (v : F.Adjusted V)
include F v

lemma low_table : (A.lowTable V).Sound n q h F.sorted.axes.lowRod F.sorted.axes.lowGoal := by
  have x := F.tall
  have y := F.wide
  have a : A.lowIndex ≤ h/2 := lastHit_le _ _
  have b : A.lowLast V ≤ h+1 := lastHit_le _ _
  constructor
  · intro k hk
    change k ≤ A.lowIndex at hk
    exact F.lowRows v (by omega)
  · intro k hk
    change k ≤ A.lowLast V at hk
    exact F.lowCols v (by omega)
  · exact F.lowPop v
  · apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    change i < A.lowFirst V at hi
    by_contra! e
    obtain ⟨k,g⟩ := F.low_open v (Nat.pos_of_ne_zero e)
    exact not_le_of_gt hi (first_le_hit k g)
  · symm
    apply before_pad _ (by change A.lowLast V + 1 ≤ h+2;omega)
    intro i hi
    change A.lowLast V + 1 ≤ i at hi
    by_contra! e
    obtain ⟨k,g⟩ := F.low_open v (Nat.pos_of_ne_zero e)
    exact not_le_of_gt hi (hit_le_last k g)
  right
  symm
  apply before_pad _ (by change A.lowIndex + 1 ≤ q+2;omega)
  intro i hi
  change A.lowIndex + 1 ≤ i at hi
  by_contra! e
  exact not_le_of_gt hi (F.low_limit (Nat.pos_of_ne_zero e))

lemma high_table : (A.highTable V).Sound n q h F.sorted.axes.highRod F.sorted.axes.highGoal := by
  have x := F.tall
  have b : A.highLast ≤ h+1 := lastHit_le _ _
  constructor
  · intro k hk
    change (if k ≤ A.highIndex then 0 else A.highRows V k).Holds _ _
    split
    · rename_i he
      have z : before F.sorted.axes.highRod k = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        by_contra! e
        exact not_le_of_gt (hi.trans_le he) (F.high_limit (Nat.pos_of_ne_zero e))
      rw [z]
      exact Band.zero _
    exact F.highRows v hk
  · intro k hk
    change k ≤ A.highLast at hk
    exact F.highCols v (by omega)
  · exact F.highPop v
  · apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    change i < A.highFirst V at hi
    by_contra! e
    obtain ⟨k,g⟩ := F.high_open v (Nat.pos_of_ne_zero e)
    exact not_le_of_gt hi (first_le_hit k g)
  · symm
    apply before_pad _ (by change A.highLast + 1 ≤ h+2;omega)
    intro i hi
    change A.highLast + 1 ≤ i at hi
    by_contra! e
    obtain ⟨k,g⟩ := F.high_open v (Nat.pos_of_ne_zero e)
    exact not_le_of_gt hi (hit_le_last k ((Bool.and_eq_true _ _).mp g).1)
  exact .inl rfl

lemma process_sound (fit : A.fits) : (A.process V).Sound F.sorted.axes :=
  ⟨F.low_table v,F.high_table v,fun _ _ => F.toContext.additions _,fun _ e => F.toContext.extras fit e⟩

end Frame

theorem evaluate_sound (s : Sizing n m q h X) (B : Base n m q h X long)
    (hh : h < 400) (u : Bounds n m h X L U R D p)
    (ok : review h long L U R D p) :
    ∃ F : Flow (Reserve.middle h) B.book, ∃ Z : Axes F, (evaluate h long L U R D p).Sound Z := by
  let A : Model h long := ⟨R,D,p⟩
  let E : Context n m q h X L U long A := ⟨s,B,hh,u⟩
  rw [review,Bool.and_eq_true] at ok
  have e : A.reviewWith (adjust h (2*L-1) (2*U-1)) := by
    rw [← funext (fastAdjust_eq h (2*L-1) (2*U-1))]
    exact ok.2
  have dom := E.domain (of_decide_eq_true ok.1)
  obtain ⟨x,y,_,a,b,c,H⟩ := E.prepared dom e
  let F : Frame n m q h X L U long A x y := ⟨E,a,b,c,H⟩
  refine ⟨H.flow,H.axes,?_⟩
  rw [evaluate,funext (fastAdjustSum_eq h (2*L-1) (2*U-1))]
  exact F.process_sound (F.adjusted dom) ((Bool.and_eq_true _ _).mp e).2

theorem reviewed_central (s : Sizing n m q h X) (B : Base n m q h X long)
    (hh : h < 400) (u : Bounds n m h X L U R D p)
    (ok : review h long L U R D p)
    (ok' : (evaluate h long L U R D p).fast h (2*L-1) (2*U-1))
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  obtain ⟨F,Z,c⟩ := evaluate_sound s B hh u ok
  have hl : 1 ≤ L := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).1
  let E : Context n m q h X L U long ⟨R,D,p⟩ := ⟨s,B,hh,u⟩
  exact c.fast_central (E.domain hl) s ok' π hπ

end Furedi.Outer.Design.Middle
