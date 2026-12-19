import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedZoneRun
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

def atLocalRoof (k : Nat) (policy : Program 3) (g i q : Term n) :=
  Formula.eq (action k policy g i) (original (issueDraw k (now k policy g i).board (Permanent.roof q)))

def localRoofResult (k : Nat) (policy : Program 3) (g i q : Term n) :=
  let src := now k policy g i
  let j := Term.unary .succ i
  let dst := now k policy g j
  let b := debit src.board
  let N := (header g).budget
  Formula.conj (Inputs.passes (check k policy) j g)
    (.conj (active k policy g j)
    (.conj (.eq dst.log (Series.logAt k N src.log b q 1))
    (.conj (.eq dst.board (Series.body k N src.log b q 1))
    (.conj (.eq dst.grade src.grade)
    (.conj (.eq dst.tape (Series.tapeAt k src.tape q 1)) (SourceBudget.spent src.board dst.board))))))

def localRoofRun (bound : Proof Δ (slotBound k q)) (passed : Proof Δ (Inputs.passes (check k policy) i g))
    (old : Proof Δ (active k policy g i)) (cmd : Proof Δ (atLocalRoof k policy g i q))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (now k policy g i).board))) :
    Proof Δ (localRoofResult k policy g i q) := by
  let src := now k policy g i
  let dst := now k policy g (.unary .succ i)
  let v := reg k policy g i
  let t := issueDraw k src.board (Permanent.roof q)
  have hi := withinPrev bound
  have plan := roofPlan (k := k) (debit src.board) (i := q) hi
  have out := drawEq (Frame.paid fuel) plan
  have test : Proof Δ (standardGuard k (fst g) v t) :=
    drawOK (src := src) (cfg := header g) out (Frame.paid fuel) plan
  have ok : Proof Δ (enabled k policy g i) := originalOK (.refl v) cmd test
  have next := Proof.conjLeft (advanceSafe old ok)
  have eq := (succEq (Δ := Δ) k policy g i).eqTrans
    ((originalEq (.refl v) cmd k (fst g)).eqTrans (updateEq _ _ _ _))
  have data := rightField (rightField out)
  have arg := rightField (leftField (rightField data))
  have written := Generate.first eq (leftField out) (leftField (rightField out))
  have ctrl := rightField (rightField (rightField written))
  have tape : Proof Δ (.eq dst.tape (Series.tapeAt k src.tape q 1)) :=
    (rightField ctrl).eqTrans (mapTwo (game k).snoc (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode arg (.refl _))))
  have prev := (Proof.conjLeft (Proof.conjLeft old)).eqTrans
    (mapOne .succ (mapTwo .pairCode (.refl _) (Frame.paid fuel)))
  have machine := Series.runEq prev hi 0
  have same := (Proof.conjLeft (Proof.conjLeft next)).symmEq.eqTrans
    ((mapTwo (Machine.replay (Machine.init k) (moves k)) tape (.refl _)).eqTrans machine)
  have rawEq := (predSucc _).symmEq.eqTrans ((mapOne .pred same).eqTrans (predSucc _))
  have log := (pairFields.left _ _).symmEq.eqTrans (leftField rawEq)
  have board := (pairFields.right _ _).symmEq.eqTrans (rightField rawEq)
  let b := src.board
  have paid := batchPaid (Δ := Δ) k (header g).budget src.log (fst b) (parts b) (companions b)
    (charge b) (pointer b) q 1
  have cost : Proof Δ (SourceBudget.spent b (Series.body k (header g).budget src.log (debit b) q 1)) :=
    .conjIntro ((Proof.impElim (zeroCases _) fuel).eqTrans
      (mapOne .succ (leftField paid).symmEq)) (rightField paid)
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
