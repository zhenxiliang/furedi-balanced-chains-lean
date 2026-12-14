import FTRows
import FTStock
import FTHarvest

/-!
# Soundness of a local finite certificate

A valid stock realizes a template on every rod. The resulting chains
extend any given central inclusion matching. The standard minimum-chain
statement follows after choosing one such matching.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {K k d : ℕ} {s : Stock}

def Solved (n : ℕ) : Prop :=
  n = 2*(n/2)+1 ∧
    ∀ π : ↥(lev n (n/2)) ≃ ↥(lev n (n/2+1)), (∀ z, z.val ⊆ (π z).val) →
      Nonempty (Inner.CentralPartition π)

theorem Solved.minimum (p : Solved n) : BalancedMin n := by
  obtain ⟨π,hπ⟩ := Inner.central_matching p.1
  obtain ⟨D⟩ := p.2 π hπ
  exact D.balanced p.1

theorem Solved.of_central (hn : n=2*m+1)
    (t : ∀ π : ↥(lev n m) ≃ ↥(lev n (m+1)), (∀ z, z.val ⊆ (π z).val) →
      Nonempty (Inner.CentralPartition π)) : Solved n := by
  refine ⟨by omega,?_⟩
  rw [show n/2=m by omega]
  exact t

namespace Pattern

def extend (long : Bool) (D : ℕ) (p : Pattern) : Pattern :=
  ⟨p.first,p.rest ++ filler long D⟩

lemma parts_extend (p : Pattern) (long : Bool) (D : ℕ) :
    (p.extend long D).parts = p.parts ++ filler long D := rfl

lemma extend_valid {p : Pattern} (hp : p.valid h long style) (hh : 3 ≤ h) (D : ℕ) :
    (p.extend long D).valid h long style := by
  simpa only [valid,extend,List.all_append,filler_good hh,Bool.and_true] using hp

lemma extend_len (p : Pattern) (long : Bool) (i : Rod n q)
    (h0 : 2 ≤ K) (hK : K+2 ≤ q) :
    (p.extend long (loose K long i)).extent long = p.extent long + loose K long i := by
  rw [extent,parts_extend,List.map_append,List.sum_append,filler_extent h0 hK]
  rfl

lemma extend_total (p : Rod n q → Pattern) (long : Bool) (t : ℕ)
    (hq : q ≤ n/2) (h0 : 2 ≤ K) (hK : K+2 ≤ q) :
    (∑ i, ((p i).extend long (loose K long i)).hits t) =
      (∑ i, (p i).hits t) + supply n q K long t := by
  simp only [hits,parts_extend,List.map_append,List.sum_append,sum_add_distrib,
    total_fillers hq h0 hK]

end Pattern

theorem Plan.solved (P : Plan n m q h K d long style s) : Solved n := by
  obtain ⟨p,hp,hlen,hcnt⟩ := P.assign
  obtain ⟨V⟩ := P.head.pad
  let w (i : Rod n q) := (p i).extend long (loose K long i)
  have a := P.head
  have good (i) : (w i).valid h long style := Pattern.extend_valid (hp i) a.types _
  have extent (i) : (w i).extent long = q+1-birth n q i := by
    rw [show w i = _ from rfl,Pattern.extend_len _ _ _ a.short a.room,hlen]
    exact Nat.add_sub_of_le (retained_range a.short long i).2.2
  have totals (t) (ht : t < h) :
      (∑ i, (w i).hits t) + (if t=0 then d else 0) = demand n q t := by
    unfold w
    rw [Pattern.extend_total _ _ _ a.mid a.short a.room,hcnt]
    exact P.items t ht
  exact Solved.of_central a.odd (local_central a.toParams (inventory a.mid) V good extent totals)

theorem checked (n m q h K d : ℕ) (long style : Bool) (s : Stock)
    (hc : check n m q h K d long style s = true) : Solved n :=
  (recover hc).solved

end Furedi.Outer.FiniteTable
