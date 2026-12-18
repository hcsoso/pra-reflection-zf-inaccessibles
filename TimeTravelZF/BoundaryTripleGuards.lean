import TimeTravelZF.BoundaryTripleKeys
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

variable {cfg : Header n} {src dst : Row n}

namespace Insertion

/-- The insert itself is a return key, despite having flag zero.
Only its companion must be a roof. -/
def leftGuards (p : Term n) (live : Proof Δ (nonzeroTerm N))
    (same : Proof Δ (.eq (level k b x) a)) :
    let ins := insertDot k N p b x
    let key := width k b
    let marker := middle k N p b x
    Return.Guards Δ k N (log k N p b x a) (board k N p b x a) key marker marker key
      ins (middleDot k N p b x a) (base k N p b x) ins key := by
  have first := insertHit (Δ := Δ) k N p b x
  have h := beforeMiddle (Δ := Δ) k N p b x
  have bound := extendBound (withinPrev (beforeLast (Δ := Δ) k N p b x a)) h
  exact ⟨.conjLeft (both N p same),
    Return.old _ _ _ _ _ _ (Return.old _ _ _ _ _ _ first),
    Return.old _ _ _ _ _ _ (middleHit _ _ _ _ _ _),
    Return.flagEq _ _ _ _ _, prevPage _ _ _ _ _ _, first,
    Reserve.entry _ _ _ (Travel.Agreement.rangeSlot h),
    liveEq (Return.creditEq _ _ _ _ _).symmEq live, Return.creditEq _ _ _ _ _,
    Return.selfAfter _ _ _ _ _ _ bound, .refl _⟩

def rightGuards (p : Term n) (live : Proof Δ (nonzeroTerm N))
    (same : Proof Δ (.eq (level k b x) a)) :
    let mid := middleDot k N p b x a
    let key := middle k N p b x
    let marker := last k N p b x a
    Return.Guards Δ k N (log k N p b x a) (board k N p b x a) key marker marker key
      mid (endDot k N p b x a) (firstRoof k N p b x a) mid key := by
  have first := middleHit (Δ := Δ) k N p b x a
  have h := beforeLast (Δ := Δ) k N p b x a
  exact ⟨.conjRight (both N p same),
    Return.old _ _ _ _ _ _ first, endHit _ _ _ _ _ _,
    Return.flagEq _ _ _ _ _, endPage _ _ _ _ _ _, first,
    Reserve.entry _ _ _ (Travel.Agreement.rangeSlot h),
    liveEq (Return.creditEq _ _ _ _ _).symmEq live, Return.creditEq _ _ _ _ _,
    Return.selfAfter _ _ _ _ _ _ h, .refl _⟩
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
