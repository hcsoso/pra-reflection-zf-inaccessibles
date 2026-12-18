import TimeTravelZF.BoundaryTripleIssue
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

open Generate Command


def roofs (k : Nat) (cfg : Header n) (src : Row n) :=
  let b := src.board
  pairRow k cfg src (fst b) (parts b) (companions b) (charge b) (pointer b) .zero

def pairReady (old : Proof Δ (ready k cfg src))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel src.board))) :
    Proof Δ (ready k cfg (roofs k cfg src)) := by
  have pre := setBoard old (Frame.paid fuel)
  exact .conjRight (Reserve.draw 1 (.conjLeft pre) (fitOfGap (zeroAdd (.numeral k))) (.conjRight pre))

def pairSpent (k : Nat) (cfg : Header n)
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel src.board))) :
    Proof Δ (Launch.SourceBudget.spent src.board (roofs k cfg src).board) := by
  let b := src.board
  have eq := batchPaid (Δ := Δ) k cfg.budget src.log (fst b) (parts b) (companions b)
    (charge b) (pointer b) .zero 2
  exact .conjIntro ((Proof.impElim (zeroCases _) fuel).eqTrans
    (mapOne .succ (leftField eq).symmEq)) (rightField eq)

def pairKeep (old : Proof Δ (ChoiceBatch.linked k cfg.budget src.log src.board x z u j i A B c C D)) :
    let dst := roofs k cfg src
    Proof Δ (ChoiceBatch.linked k cfg.budget dst.log dst.board x z u j i A B c C D) :=
  ((ChoiceBatch.unpack old).pay.series .zero 2).give

def pairFresh (k : Nat) (cfg : Header n) (src : Row n) :
    let dst := roofs k cfg src
    Proof Δ (ChoiceBatch.fresh k cfg.budget src.log (debit src.board) .zero dst.log dst.board 0) :=
  ChoiceBatch.register k cfg.budget src.log (debit src.board) .zero 0 (.refl _) (.refl _)

def afterPairs (k : Nat) (cfg : Header n) (src : Row n) :=
  roofs k cfg (roofs k cfg src)

def pairResult (k : Nat) (cfg : Header n) (src : Row n) :=
  let mid := roofs k cfg src
  let dst := roofs k cfg mid
  Formula.conj (ready k cfg dst)
    (.conj (Launch.SourceBudget.spent src.board mid.board)
    (.conj (Launch.SourceBudget.spent mid.board dst.board)
    (.conj (ChoiceBatch.fresh k cfg.budget src.log (debit src.board) .zero dst.log dst.board 0)
      (ChoiceBatch.fresh k cfg.budget mid.log (debit mid.board) .zero dst.log dst.board 0))))

def twoPairs (old : Proof Δ (ready k cfg src))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ .one))) :
    Proof Δ (pairResult k cfg src) := by
  have pos := positiveOf (extendBound fuel (incBound (fitOfGap (zeroAdd .one))))
  have first := pairSpent (src := src) k cfg pos
  have next := positiveOf (Ordinary.spend (.conjLeft first) fuel)
  have mid := pairReady old pos
  exact .conjIntro (pairReady mid next) (.conjIntro first
    (.conjIntro (pairSpent (src := roofs k cfg src) k cfg next)
      (.conjIntro (pairKeep (src := roofs k cfg src) (cfg := cfg) (pairFresh k cfg src))
        (pairFresh k cfg (roofs k cfg src)))))
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
