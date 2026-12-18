import TimeTravelZF.BoundaryMixedStart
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

def atPair (k : Nat) (policy : Program 3) (g i : Term n) :=
  Formula.eq (action k policy g i) (original (issuePair (now k policy g i).board .zero))

def pairResult (k : Nat) (policy : Program 3) (g i : Term n) :=
  let src := now k policy g i
  let j := Term.unary .succ i
  let dst := now k policy g j
  let ref := Insertion.roofs k (header g) src
  Formula.conj (Inputs.passes (check k policy) j g)
    (.conj (active k policy g j)
    (.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade src.grade)
    (.conj (.eq dst.tape ref.tape) (SourceBudget.spent src.board dst.board))))))

def pairRun (passed : Proof Δ (Inputs.passes (check k policy) i g))
    (old : Proof Δ (active k policy g i)) (cmd : Proof Δ (atPair k policy g i))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (now k policy g i).board))) :
    Proof Δ (pairResult k policy g i) := by
  let src := now k policy g i
  let dst := now k policy g (.unary .succ i)
  let v := reg k policy g i
  let t := issuePair src.board .zero
  have hi := fitOfGap (zeroAdd (Δ := Δ) (.numeral k))
  have test : Proof Δ (standardGuard k (fst g) v t) :=
    ChoiceBatch.guard (src := src) (cfg := header g) (.refl t) fuel hi
  have ok : Proof Δ (enabled k policy g i) := originalOK (.refl v) cmd test
  have next := Proof.conjLeft (advanceSafe old ok)
  have eq := (succEq (Δ := Δ) k policy g i).eqTrans
    ((originalEq (.refl v) cmd k (fst g)).eqTrans (updateEq _ _ _ _))
  have out := Proof.refl (Δ := Δ) t
  have data := rightField (rightField out)
  have arg := rightField (leftField (rightField data))
  have written := Generate.paired eq (leftField out) (leftField (rightField out))
  have ctrl := rightField (rightField (rightField written))
  have tape : Proof Δ (.eq dst.tape (Series.tapeAt k src.tape .zero 2)) :=
    (rightField ctrl).eqTrans (mapTwo (game k).snoc (.refl _)
      (mapTwo .nodeCode (.refl _) (ChoiceBatch.batchEq arg)))
  have prev := (Proof.conjLeft (Proof.conjLeft old)).eqTrans
    (mapOne .succ (mapTwo .pairCode (.refl _) (Frame.paid fuel)))
  have machine := Series.runEq prev hi 1
  have same := (Proof.conjLeft (Proof.conjLeft next)).symmEq.eqTrans
    ((mapTwo (Machine.replay (Machine.init k) (moves k)) tape (.refl _)).eqTrans machine)
  have rawEq := (predSucc _).symmEq.eqTrans ((mapOne .pred same).eqTrans (predSucc _))
  have log := (pairFields.left _ _).symmEq.eqTrans (leftField rawEq)
  have board := (pairFields.right _ _).symmEq.eqTrans (rightField rawEq)
  have cost := Insertion.pairSpent (src := src) k (header g) fuel
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  exact .conjIntro ((Inputs.yes (give ok)).eqTrans passed) (.conjIntro next
    (.conjIntro log (.conjIntro board (.conjIntro (leftField ctrl) (.conjIntro tape
      (.conjIntro ((Proof.conjLeft cost).eqTrans (mapOne .succ (mapOne .leftCode ctl).symmEq))
        ((mapOne .rightCode ctl).eqTrans (Proof.conjRight cost))))))))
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
