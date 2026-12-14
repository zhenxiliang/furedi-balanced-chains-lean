import RWCoarse

/-!
# Compressed box and cap proposals for integer interval leaves

Two packed naturals record the box corners. Their coordinates are
still checked against the actual cumulative axes. The third natural
proposes one cap per positive length. Its values are likewise checked,
including the range, both volume tests and the periodic gap.

No assumption on the decoding source is required. Malformed digits
cannot certify a false inequality. The geometry only consumes the
proved numerical interface.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire BooleanExtensions
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Hints

/-- Column indices fit in nine bits and row indices in eleven bits
for the height range 40 through 399. -/
def readCell (code i x y : ℕ) : Cell :=
  let w := code >>> (40*i)
  ⟨x,y,w % 2048,(w >>> 11) % 2048,(w >>> 22) % 512,(w >>> 31) % 512⟩

def readCap (code d : ℕ) := (code >>> (9*(d-1))) % 512

def interval (T : AxisTable) (count i : ℕ) : List (ℕ × ℕ) :=
  let x := i*T.pop.hi/count
  let y := (i+1)*T.pop.hi/count
  if x < T.pop.lo && T.pop.lo < y then [(x,T.pop.lo),(T.pop.lo,y)] else [(x,y)]

def cells (T : AxisTable) (count code : ℕ) : List Cell :=
  (((List.range count).flatMap (interval T count)).zipIdx).map
    (fun t => readCell code t.2 t.1.1 t.1.2)

def tables (P : Processed) (count low high : ℕ) : Tables :=
  ⟨cells P.low count low,cells P.high count high⟩

def priced (T : Tables) (P : Processed) (h nlo nhi caps : ℕ) :=
  let W := Price.build T P h nlo nhi
  T.charts P h && W.valid &&
    (List.range (Reserve.middle h).d₁).all (fun i => W.check h (i+1) (readCap caps (i+1)))

theorem sound {T : Tables} {P : Processed} {h nlo nhi caps : ℕ}
    (ok : priced T P h nlo nhi caps) : T.certify P h nlo nhi (readCap caps) := by
  simp only [priced,Bool.and_eq_true,List.all_eq_true] at ok
  rw [Tables.certify,Bool.and_eq_true,List.all_eq_true]
  exact ⟨ok.1.1,fun i hi => Price.check_sound ok.1.2 (List.mem_range.mp hi) (ok.2 i hi)⟩

end Hints

/-- The box count and all three packed integers are untrusted inputs. -/
def Processed.hinted (P : Processed) (h nlo nhi count low high caps : ℕ) : Bool :=
  Hints.priced (Hints.tables P count low high) P h nlo nhi caps

variable {n m q h nlo nhi X count low high caps : ℕ} {P : Processed}
    {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.middle h) A}
    {Z : Axes F}
namespace Processed.Sound
variable (C : P.Sound Z) (D : Domain n h nlo nhi) (s : Sizing n m q h X)

noncomputable def from_hints (ok : P.hinted h nlo nhi count low high caps) : F.Check :=
  C.checked D _ (Hints.sound (T := Hints.tables P count low high) ok)

include C D s

theorem hinted_minimum (ok : P.hinted h nlo nhi count low high caps) : BalancedMin n :=
  s.from_matrix s.middle_setup (C.from_hints D ok)

theorem hinted_central (ok : P.hinted h nlo nhi count low high caps)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  s.from_matrix_central s.middle_setup (C.from_hints D ok) π hπ

end Processed.Sound
end Furedi.Outer.Design.Middle
