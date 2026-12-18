import TimeTravelZF.BoundaryMixedPhase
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

variable {clock : Program 1} {arg rest : Program 3}

def beginSegment (atTime : Proof Δ (.eq (.unary clock g) i))
    (passed : Proof Δ (Inputs.passes (checkCode k policy) i g))
    (value : Proof Δ (.eq (.ternary arg i (word k policy g i) g) x))
    (ok : Proof Δ (Insertion.allowed k (decode (word k policy g i)) x))
    (driver rest : Program 3) :
    let mixed := segment k clock policy arg driver rest
    let src := decode (word k policy g i)
    Proof Δ (.conj (.eq (reg k mixed g i) (word k policy g i))
      (.conj (Inputs.passes (check k mixed) (.unary .succ i) g)
        (matchesRow (now k mixed g (.unary .succ i)) (Insertion.issue k (header g) src x)))) := by
  let next := phase k clock arg driver rest
  let mixed := segment k clock policy arg driver rest
  have bound := replaceBound atTime.symmEq (.refl _) (withinSelf i)
  have old := Proof.impElim (.impElim (sameProof k clock policy next g i) bound) passed
  have eq := Proof.conjRight old
  let v := reg k mixed g i
  let w := word k policy g i
  have number := (mapThree arg (.refl i) eq (.refl g)).eqTrans value
  have cmd := (phase0 k policy arg driver rest v atTime).eqTrans (mapTwo .pairCode (.refl _) number)
  have run := insertStep (.conjLeft old) cmd (allowEq eq ok)
  have step := (succEq (Δ := Δ) k mixed g i).eqTrans (machineEq _ _ _ _).symmEq
  have same := (mapThree (machine k) (.refl (fst g)) eq cmd).eqTrans (machineEq _ _ _ _)
  have exactRow := insertionEq (Δ := Δ) (.refl (requestInsert x)) k (fst g) w
  exact .conjIntro eq (.conjIntro (.conjLeft run) (decodeEq (step.eqTrans (same.eqTrans exactRow))))

def fromIssue {dst : Row n}
    (same : Proof Δ (matchesRow dst src))
    (grade : Proof Δ (.eq src.grade .one))
    (link : Proof Δ (ChoiceBatch.fresh k N p b .zero src.log src.board 0))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ .one))) :
    Proof Δ (.conj (.eq dst.grade .one)
      (.conj (ChoiceBatch.fresh k N p b .zero dst.log dst.board 0)
        (Internal.lower (Frame.fuel dst.board) (.unary .succ .one)))) := by
  have board := Proof.conjLeft (Proof.conjRight same)
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  have first := Proof.conjRight (Proof.conjRight (Proof.conjRight same))
  have second := Proof.conjRight (Proof.conjRight (Proof.conjRight first))
  have third := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight second)))
  exact .conjIntro (third.eqTrans grade)
    (.conjIntro ((ChoiceBatch.unpack link).change (.conjLeft same) board).give
      (replaceBound (mapOne .leftCode ctl).symmEq (.refl _) fuel))

def throughSegment (atTime : Proof Δ (.eq (.unary clock g) i))
    (old : Proof Δ (carrying k (segment k clock policy arg driver rest) g (.unary .succ i) p b))
    (fuel : Proof Δ (Internal.lower
      (Frame.fuel (now k (segment k clock policy arg driver rest) g (.unary .succ i)).board)
      (.unary .succ .one)))
    (target : Proof Δ (.eq (.ternary driver (Ordinary.bump 3 i)
      (reg k (segment k clock policy arg driver rest) g (Ordinary.bump 3 i)) g)
      (call k (header g).budget p b)))
    (credit : Proof Δ (Internal.lower (header g).budget (.unary .succ .one))) :
    let mixed := segment k clock policy arg driver rest
    Proof Δ (.conj (pairResult k mixed g (.unary .succ i))
      (.conj (pairResult k mixed g (Ordinary.bump 2 i))
        (returned k mixed g (Ordinary.bump 3 i) p b))) := by
  have both := bothPairs old (phase1 k policy arg driver rest _ atTime)
    (phase2 k policy arg driver rest _ atTime) fuel
  have last := callRun (.conjRight (.conjRight both)) (phase3 k policy arg driver rest _ atTime)
    target credit
  exact .conjIntro (.conjLeft both) (.conjIntro (.conjLeft (.conjRight both)) last)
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
