import GMCells
import HGHighType

/-! The main positive types for the uniform height-400 bounds. -/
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
open Medium
namespace Base
variable (D : Base n m q h X long) (hh : 400 ≤ h)
include D hh

lemma mid_size : Sizing n m q h X := by
  have hi := D.params.near
  have b := Nat.pow_le_pow_left hh 2
  have hn : 4203 ≤ n := by omega
  have e := sandwich D.params.odd hn D.split D.rem
  exact ⟨D.params.odd,hn,D.params.cut,D.split,D.rem,D.height,e.2.1,e.2.2⟩

lemma mid_space : 49*h ≤ q := (D.mid_size hh).width

lemma mid_square_room : 100*h^2 ≤ W n := by
  have s := D.mid_size hh
  have n0 := s.start
  have sh := s.wide
  have sn := s.odd
  have k := Nat.pow_le_pow_left (show 5*h ≤ n by omega) 2
  rw [mul_pow] at k
  have := width_quadratic (n:=n) (by omega)
  omega

lemma mid_linear_room : 20000*h ≤ W n := by
  have c := Nat.mul_le_mul_right h hh
  have e := D.mid_square_room hh
  rw [sq] at e
  omega

lemma mid_picked_empty (ht : 10000*t ≤ 1125*h) : picked n q h t = 0 := by
  have s := D.mid_size hh
  have hf := s.cut
  have a := (s.mid_rank_bounds hh (i:=h+1) (a:=10000) (b:=10025)
    (by omega) (by omega) (by omega)).2
  have b := (s.mid_rank_bounds hh (i:=h-(t+1)) (a:=8850) (b:=10000)
    (by omega) (by omega) (by omega)).2
  have c := (add_le_add a b).trans Medium.left_rank
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  rw [ratioAt,ratioAt,← add_div,div_le_one wp,layerSize,layerSize,
    show m-(h+1)=q-1 by omega,show m-(h-(t+1))=q+t+1 by omega] at c
  apply D.picked_none (by omega)
  exact_mod_cast c

lemma mid_picked_full (ht : 1250*h ≤ 10000*t) (hu : t < h) :
    picked n q h t = posType n q t := by
  have s := D.mid_size hh
  have hf := s.cut
  have a := (s.mid_rank_bounds hh (i:=h+1) (a:=10000) (b:=10025)
    (by omega) (by omega) (by omega)).1
  have b := (s.mid_rank_bounds hh (i:=h-t) (a:=0) (b:=8750)
    (by omega) (by omega) (by omega)).1
  have c := Medium.right_rank.trans (add_le_add a b)
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  rw [ratioAt,ratioAt,← add_div,one_le_div wp,layerSize,layerSize,
    show m-(h+1)=q-1 by omega,show m-(h-t)=q+t by omega] at c
  apply D.picked_full hu
  exact_mod_cast c

lemma mid_picked_gap (ht : 1250*h ≤ 10000*t) :
    picked n q h t = layerGap n m (h-t) := by
  rcases lt_or_ge t h with a|a
  · rw [D.mid_picked_full hh ht a,D.type_gap a]
  rw [D.picked_end a,Nat.sub_eq_zero_of_le a,D.gap_zero]

lemma mid_aux_empty (ht : 1250*h ≤ 10000*t) (hu : t < h) :
    auxCount n q h X long t = 0 := by
  rw [auxCount,if_pos hu,mainUse,if_neg (by omega),if_neg (by omega),
    D.mid_picked_full hh ht hu,demand,if_neg (by omega),posType]
  omega

lemma mid_nonactive (hl : 2 ≤ i) (hu : 10000*i ≤ 1125*h) : D.book.targets i = 0 := by
  apply D.nonactive hl
  · exact D.mid_picked_empty hh (by omega)
  exact D.mid_picked_empty hh (by omega)

lemma mid_supplement_cap (hi : 2700*h < 10000*i) : D.book.additions i = 0 := by
  apply D.additions_support (d:=2700*h/10000) _ _ (by omega)
  · intro t ht he
    have g : 10000*t < 1250*h := by
      by_contra! k
      rw [singles,D.mid_aux_empty hh k ht,Nat.zero_sub] at he
      omega
    cases long <;> simp <;> omega
  · intro t ht he
    have g : 10000*t < 1250*h := by
      by_contra! k
      have z := inPairs_le n q h X long t
      rw [D.mid_aux_empty hh k ht] at z
      omega
    omega

end Base

end Furedi.Outer.Design
