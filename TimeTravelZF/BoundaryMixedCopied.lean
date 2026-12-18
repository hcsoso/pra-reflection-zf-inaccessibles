import TimeTravelZF.BoundaryTableSegmentLaw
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

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Mixed

variable {dst : Row n}

def callerPage (k : Nat) (N p b : Term n) := Series.body k N p b .zero 1

def callerFields (k : Nat) (N p b : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  ChoiceBatch.pasteData N z x .zero (Reserve.time k N p b .zero 0)
    (Reserve.time k N p b .zero 1) N (indices x) (indices z)

def copiedPair (k : Nat) (N v q : Term n) (src dst : Row n) :=
  let u := debit src.board
  let x := Series.handle k N src.log u .zero 0
  let z := Series.handle k N src.log u .zero 1
  ChoiceBatch.linked k N dst.log dst.board (image k v x) (image k v z)
    (Series.body k N src.log u .zero 1) x .zero (Reserve.time k N src.log u .zero 0)
    (Reserve.time k N src.log u .zero 1) (remaining N q)
    (translated k v (indices x)) (translated k v (indices z))

def newPair (step : Proof Δ (pairResult k policy g i)) :
    let src := now k policy g i
    let dst := now k policy g (.unary .succ i)
    Proof Δ (ChoiceBatch.fresh k (header g).budget src.log (debit src.board) .zero dst.log dst.board 0) := by
  have eq := Proof.conjRight (Proof.conjRight step)
  exact ChoiceBatch.register k (header g).budget _ _ .zero 0
    (.conjLeft eq) (.conjLeft (.conjRight eq))

def keepPair (step : Proof Δ (pairResult k policy g i))
    (old : Proof Δ (ChoiceBatch.fresh k (header g).budget p b .zero
      (now k policy g i).log (now k policy g i).board 0)) :
    let dst := now k policy g (.unary .succ i)
    Proof Δ (ChoiceBatch.fresh k (header g).budget p b .zero dst.log dst.board 0) := by
  have eq := Proof.conjRight (Proof.conjRight step)
  exact (((ChoiceBatch.unpack old).pay.series .zero 2).change
    (.conjLeft eq) (.conjLeft (.conjRight eq))).give

def copyPair (step : Proof Δ (returned k policy g i p b))
    (old : Proof Δ (ChoiceBatch.fresh k (header g).budget src.log (debit src.board) .zero
      (now k policy g i).log (now k policy g i).board 0)) :
    let N := (header g).budget
    Proof Δ (copiedPair k N (callerPage k N p b) (callerFields k N p b)
      src (now k policy g (.unary .succ i))) := by
  let N := (header g).budget
  have eq := Proof.conjRight (Proof.conjRight step)
  have right := (ChoiceBatch.unpack old).copyRight (callerPage k N p b) (callerFields k N p b)
  exact (right.change (.conjLeft eq) (.conjLeft (.conjRight eq))).give

def fullCap (k : Nat) (N p b : Term n) :
    Proof Δ (.eq (cap (callerFields k N p b)) (.unary .pred N)) :=
  mapOne .pred (paidFields _ _ _ _ (Reserve.amount _ _ _ _))

def exactCredit (k : Nat) (p b : Term n) (live : Proof Δ (nonzeroTerm N)) :
    Proof Δ (.eq (remaining N (callerFields k N p b)) (.unary .pred N)) := by
  have e := Proof.impElim (zeroCases _) live
  have eq := fullCap (Δ := Δ) k N p b
  have le := replaceBound e.symmEq eq.symmEq (withinNext (withinSelf (.unary .pred N)))
  exact (capWins le).eqTrans eq
end Mixed
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
