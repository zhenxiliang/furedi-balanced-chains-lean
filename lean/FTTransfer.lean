import FTWire
import FTMoveData

/-! Complete the finite certificates that use direct transfers.
The receiver and donor endpoints are on fixed ranks in each group. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Rewire
variable {K d k : ℕ} {s : Stock}
variable {T : Shifts}

namespace Assignment
variable (E : Assignment n q K long s T) (D : Moving n m q h K d long s T)
    (V : Virtual E.born q long false d)

lemma jump (g : Fin T.length) : Jump n ((E.wire D V).low₂ g) ((E.wire D V).high₂ g) := by
  have e := D.shifts _ (T.get_mem g)
  have b : 64 * W n ≤ Fintype.card (Crew T g) * n^2 := by
    rw [show Fintype.card (Crew T g) = (T.get g).count from Fintype.card_fin _]
    exact e.many
  apply ExactFlow.SingleZone.jump D.dim e.low e.high b
  · intro i
    rfl
  intro i
  rw [Wiring.high₂_apply,Run.last,Run.point_rank]
  change q-(0+(((E.cuts D V).head (E.recvIndex d ⟨g,i⟩)).len-1)) = q
  rw [E.recv_head_len]
  simp

include E D V in
lemma solved : Solved n := by
  have t := (E.located D).tickets D.head.toParams (E.stock_inv D.head.mid) V (E.items D)
  apply Solved.of_central D.head.odd
  apply t.wired (E.wire D V) (E.valid D V) (fun g => g.elim) (E.jump D V)
  simpa only [Fintype.card_empty,Fintype.card_fin,zero_add] using D.few

end Assignment

theorem Moving.solved (D : Moving n m q h K d long s T) : Solved n := by
  obtain ⟨E⟩ := D.assign
  obtain ⟨V⟩ := E.virtual D.head
  exact E.solved D V

theorem run_transfer (n m q h K bit : ℕ) (long : Bool) (s : Program) (u : MoveData)
    (hc : movingVerify n m q h K bit long s u = true) : Solved n := by
  let T := readMoves n m h K u
  let P := movingBuild n m q h K bit long s T
  exact (moving_recover (s:=P.2) (d:=P.1) (T:=T) (m:=m) (h:=h) (K:=K)
    (q:=q) (long:=long) hc).solved

end Furedi.Outer.FiniteTable
