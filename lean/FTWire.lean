import FTLocated

/-! The tagged cuts and the one round of attachment groups. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}
variable {T : Shifts}
noncomputable section
namespace Assignment
variable (E : Assignment n q K long s T) (D : Moving n m q h K d long s T)
    (V : Virtual E.born q long false d)

abbrev Index (d : ℕ) := Cell E.row ⊕ Fin d

def recvIndex (d : ℕ) : Member T ↪ E.Index d where
  toFun i := .inl (E.recv i)
  inj' _ _ e := Sum.inr.inj (Sum.inr.inj (firstCells _ |>.injective (Sum.inl.inj e)))

def owner : E.Index d → Option (Member T)
  | .inr _ => none
  | .inl j => match j.1 with
    | .inr (.inr i) => some i
    | _ => none

def front (j : E.Index d) : Run E.born q :=
  match E.owner j with
  | some i => E.tail D i
  | none => ((E.located D).grid.runs V j).blank

def cuts : Cuts E.born q (E.Index d) where
  head := (E.located D).grid.runs V
  front := E.front D V
  back j := ((E.located D).grid.runs V j).blank
  noBack _ _ := rfl

abbrev labels := (E.located D).grid.slots (E.stock_inv D.head.mid).born V

lemma recv_front (i : Member T) :
    (E.cuts D V).front (E.recvIndex d i) = E.tail D i := rfl

lemma recv_head_len (i : Member T) :
    ((E.cuts D V).head (E.recvIndex d i)).len = 1 := E.recv_size D i

lemma selected (j : E.Index d) (hp : 0 < ((E.cuts D V).front j).len) :
    ∃ i, E.recvIndex d i = j := by
  rcases j with ⟨i|i|i,j⟩|a
  · exact (Nat.lt_irrefl 0 hp).elim
  · exact (Nat.lt_irrefl 0 hp).elim
  · exact ⟨i,congrArg Sum.inl (congrArg (fun a => Sigma.mk (taker s i) a)
      (E.taker_head D i j).symm)⟩
  · exact (Nat.lt_irrefl 0 hp).elim

lemma len (j : E.Index d) :
    (E.cuts D V).len j = ((E.labels D V).tile j).len long := by
  rcases j with ⟨i|i|i,j⟩|a
  · rfl
  · rfl
  · change (E.cuts D V).len (.inl ⟨taker s i,j⟩) =
      ((E.row (taker s i)).tile j).len long
    rw [E.taker_head D i j,E.recv_len D]
    change (E.cuts D V).len (E.recvIndex d i) = _
    rw [Cuts.len,Cuts.demand,E.recv_head_len D V,E.recv_front]
    change 1+((group i).amount+0) = (group i).amount+1
    omega
  · change 0 = (Tile.one 0).len long
    rw [(V.zero (Nat.zero_lt_of_lt a.isLt)).1]
    rfl

lemma valid :
    let L := E.labels D V
    (E.cuts D V).Valid L.token L.kind L.rep L.pairs long := by
  let L := E.labels D V
  refine ⟨L.token_valid,L.token_unique,fun j => (E.len D V j).trans (L.token_len long j).symm,?_⟩
  intro j a ha hp
  have hh : 0 < ((E.cuts D V).head j).len := by
    by_cases h : 0 < ((E.cuts D V).front j).len
    · obtain ⟨i,rfl⟩ := E.selected D V j h
      rw [E.recv_head_len]
      norm_num
    have b : ((E.cuts D V).back j).len = 0 := rfl
    rw [Cuts.len,Cuts.demand,b] at hp
    omega
  rw [Cuts.first,dif_pos hh]
  exact (E.located D).grid.same_mark _ V j a ha hh

lemma volume_cuts :
    (∑ j, (E.cuts D V).len j) = ∑ i, (q+1-E.born i) := by
  simp_rw [E.len D V]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  have a : ∑ i : Fin d, ((E.labels D V).tile (.inr i)).len long = 0 := by
    apply sum_eq_zero
    intro i _
    change (Tile.one 0).len long = 0
    rw [(V.zero (Nat.zero_lt_of_lt i.isLt)).1]
    rfl
  rw [a,add_zero,← E.volume D]
  apply sum_congr rfl
  intro i _
  exact (E.row i).sum_tile (Tile.len long)

private lemma no_overlap (j k : E.Index d)
    (e : ((E.cuts D V).head j).rod = ((E.cuts D V).front k).rod)
    (v) (hj : ((E.cuts D V).head j).Contains v)
    (hk : ((E.cuts D V).front k).Contains v) : False := by
  have h : 0 < ((E.cuts D V).front k).len := by
    unfold Run.Contains at hk
    omega
  obtain ⟨i,rfl⟩ := E.selected D V k h
  cases j with
  | inl j => exact E.tail_disjoint D i j e v hj hk
  | inr a => exact Nat.not_lt_zero _ hj.2

lemma packed : (E.cuts D V).Packed := by
  refine ⟨?_,E.volume_cuts D V⟩
  intro j k a c e v hj hk
  cases a <;> cases c
  · exact ⟨(E.located D).grid.separate_all V j k e v hj hk,rfl⟩
  · exact (E.no_overlap D V j k e v hj hk).elim
  · exact (Nat.not_lt_zero _ hk.2).elim
  · exact (E.no_overlap D V k j e.symm v hk hj).elim
  · have a : 0 < ((E.cuts D V).front j).len := by
      change ((E.cuts D V).front j).Contains v at hj
      unfold Run.Contains at hj
      omega
    have c : 0 < ((E.cuts D V).front k).len := by
      change ((E.cuts D V).front k).Contains v at hk
      unfold Run.Contains at hk
      omega
    obtain ⟨i,rfl⟩ := E.selected D V j a
    obtain ⟨l,rfl⟩ := E.selected D V k c
    change giver s i = giver s l at e
    exact ⟨congrArg (E.recvIndex d) (Sum.inl.inj (Sum.inr.inj e)),rfl⟩
  · exact (Nat.not_lt_zero _ hk.2).elim
  · exact (Nat.not_lt_zero _ hj.2).elim
  · exact (Nat.not_lt_zero _ hj.2).elim
  · exact (Nat.not_lt_zero _ hj.2).elim

def attach : Groups (E.Index d) (Fin T.length) (Crew T)
    (E.cuts D V).attach (E.cuts D V).attachKey where
  embed := E.recvIndex d
  cover j := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨by rw [E.recv_head_len];norm_num,(D.member i).pos⟩
    exact fun h => E.selected D V j h.2
  aligned _ _ _ := rfl

def wire : Wiring (E.cuts D V) Empty (fun _ => Empty) (Fin T.length) (Crew T) where
  packed := E.packed D V
  splits := Groups.none (fun _ => Nat.lt_irrefl 0)
  tails := E.attach D V

end Assignment
end

end Furedi.Outer.FiniteTable
