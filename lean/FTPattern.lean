import FTDefs

/-! Positive physical pieces are installed in list order. The first
tile may instead be an empty, fixed zero at the rod top. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

structure Pattern where
  first : Tile
  rest : List Tile
  deriving Repr

namespace Pattern

def parts (p : Pattern) : List Tile := p.first :: p.rest

def extent (long : Bool) (p : Pattern) : ℕ := (p.parts.map (Tile.len long)).sum

def hits (t : ℕ) (p : Pattern) : ℕ := (p.parts.map (Tile.hits t)).sum

def goodFirst (h : ℕ) (long style : Bool) (w : Tile) : Bool :=
  w.fits h && w.left == 0 && (!w.paired || 0 < w.len long) &&
    (!style || (long && (!w.paired || w.right != 0)))

def goodLater (h : ℕ) (long style : Bool) (w : Tile) : Bool :=
  w.fits h && 0 < w.len long && (style || (w.left != 0 && (!w.paired || w.right != 0)))

def valid (h : ℕ) (long style : Bool) (p : Pattern) : Bool :=
  goodFirst h long style p.first && p.rest.all (goodLater h long style)

abbrev Pos (p : Pattern) := Fin p.parts.length
def head (p : Pattern) : p.Pos := ⟨0,Nat.succ_pos _⟩
def tile (p : Pattern) (i : p.Pos) := p.parts.get i
def offset (p : Pattern) (long : Bool) (k : ℕ) : ℕ :=
  ((p.parts.take k).map (Tile.len long)).sum

variable {p : Pattern} {i j : p.Pos}

@[simp] lemma tile_head (p : Pattern) : p.tile p.head = p.first := rfl

@[simp] lemma offset_head (p : Pattern) (long : Bool) :
    p.offset long p.head.val = 0 := by simp [offset,head]

lemma sum_tile (p : Pattern) (f : Tile → ℕ) :
    ∑ i : p.Pos, f (p.tile i) = (p.parts.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ p.parts.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

lemma offset_mono (p : Pattern) (long : Bool) : Monotone (p.offset long) := by
  intro a b hab
  unfold offset
  simp only [List.map_take]
  have e := List.sum_take_add_sum_drop ((p.parts.map (Tile.len long)).take b) a
  rw [List.take_take,min_eq_left hab] at e
  omega

lemma offset_step (p : Pattern) (long : Bool) (i : p.Pos) :
    p.offset long i.val + (p.tile i).len long = p.offset long (i.val+1) := by
  unfold offset
  rw [List.take_succ_eq_append_getElem i.isLt,List.map_append,List.sum_append]
  simp [tile]

lemma fits (p : Pattern) (long : Bool) (i : p.Pos) :
    p.offset long i.val + (p.tile i).len long ≤ p.extent long := by
  rw [offset_step,offset,List.map_take,extent]
  exact (Nat.le_add_right _ _).trans_eq (List.sum_take_add_sum_drop _ _)

lemma step_le (long : Bool) (hij : i < j) :
    p.offset long i.val + (p.tile i).len long ≤ p.offset long j.val := by
  rw [offset_step]
  exact p.offset_mono long hij

lemma first_valid (hp : p.valid h long style) :
    p.first.fits h ∧ p.first.left = 0 ∧
    (p.first.paired → 0 < p.first.len long) ∧
    (style → long ∧ (p.first.paired → p.first.right ≠ 0)) := by
  have a := (Bool.and_eq_true _ _).mp hp |>.1
  simp only [goodFirst,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
    Bool.not_eq_true,decide_eq_true_eq,bne_iff_ne] at a
  obtain ⟨⟨⟨f,z⟩,k⟩,l⟩ := a
  refine ⟨f,z,fun e => k.resolve_left (by simp [e]),?_⟩
  intro e
  obtain ⟨u,v⟩ := l.resolve_left (by simp [e])
  exact ⟨u,fun g => v.resolve_left (by simp [g])⟩

lemma later_valid (hp : p.valid h long style) (hi : i ≠ p.head) :
    (p.tile i).fits h ∧ 0 < (p.tile i).len long ∧
      (style = false → (p.tile i).left ≠ 0 ∧ ((p.tile i).paired → (p.tile i).right ≠ 0)) := by
  have a : p.tile i ∈ p.rest := by
    rcases i with ⟨_|k,hk⟩
    · exact (hi rfl).elim
    exact List.get_mem _ ⟨k,by simpa [parts] using hk⟩
  have g := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hp).2 (p.tile i) a
  simp only [goodLater,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true,
    decide_eq_true_eq,bne_iff_ne] at g
  refine ⟨g.1.1,g.1.2,?_⟩
  intro hs
  obtain ⟨u,v⟩ := g.2.resolve_left (by simp [hs])
  exact ⟨u,fun e => v.resolve_left (by simp [e])⟩

lemma fits_all (hp : p.valid h long style) (i : p.Pos) : (p.tile i).fits h := by
  by_cases e : i = p.head
  · rw [e,tile_head]
    exact (first_valid hp).1
  exact (later_valid hp e).1

lemma style_offset (hp : p.valid h long true) (hi : i ≠ p.head) :
    0 < p.offset long i.val := by
  have b : p.head < i := by
    have h0 : p.head ≤ i := Nat.zero_le i.val
    exact lt_of_le_of_ne h0 (Ne.symm hi)
  have z := step_le long b
  rw [offset_head,zero_add,tile_head] at z
  have e := ((first_valid hp).2.2.2 rfl).1
  have f : 0 < p.first.len long := by
    rw [e]
    cases p.first <;> simp [Tile.len]
  exact f.trans_le z

end Pattern

end Furedi.Outer.FiniteTable
