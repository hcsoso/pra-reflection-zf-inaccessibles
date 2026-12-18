import TimeTravelZF.BoundaryTriplePairs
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

def callRow (k : Nat) (cfg : Header n) (src : Row n) (x z u j i A B c C D : Term n) :=
  returned k src x z z j (dot i .one A c C) (dot i .one B c D)
    u (dot i .one A cfg.budget (indices j)) .one

def recallReady (old : Proof Δ (ready k cfg src))
    (link : Proof Δ (ChoiceBatch.linked k cfg.budget src.log src.board x z u j i A B c C D))
    (credit : Proof Δ (Internal.lower c (.unary .succ .one)))
    (grade : Proof Δ (.eq src.grade .one)) :
    Proof Δ (ready k cfg (callRow k cfg src x z u j i A B c C D)) := by
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have guard := (ChoiceBatch.unpack link).guards pos
  have enough := replaceBound (Reserve.amount i A c C).symmEq (.refl _) credit
  exact .conjRight (Reserve.travel (.conjLeft old) guard (.conjRight old) enough
    (replaceBound grade.symmEq (.refl _) (withinSelf .one)))

def back (k : Nat) (cfg : Header n) (src : Row n) (p b : Term n) :=
  let N := cfg.budget
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  callRow k cfg src x z (Series.body k N p b .zero 1) x .zero
    (Reserve.time k N p b .zero 0) (Reserve.time k N p b .zero 1) N (indices x) (indices z)

def leave (k : Nat) (cfg : Header n) (src : Row n) (p b : Term n) :=
  back k cfg (afterPairs k cfg src) p b

def completed (k : Nat) (cfg : Header n) (src : Row n) (p b : Term n) :=
  let dst := afterPairs k cfg src
  Formula.conj (pairResult k cfg src)
    (.conj (ChoiceBatch.fresh k cfg.budget p b .zero dst.log dst.board 0)
      (ready k cfg (leave k cfg src p b)))

def finish (old : Proof Δ (ready k cfg src))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ .one)))
    (link : Proof Δ (ChoiceBatch.fresh k cfg.budget p b .zero src.log src.board 0))
    (credit : Proof Δ (Internal.lower cfg.budget (.unary .succ .one)))
    (grade : Proof Δ (.eq src.grade .one)) :
    Proof Δ (completed k cfg src p b) := by
  have done := twoPairs old fuel
  have mid := pairKeep (src := src) (cfg := cfg) link
  have last := pairKeep (src := roofs k cfg src) (cfg := cfg) mid
  exact .conjIntro done (.conjIntro last
    (recallReady (src := afterPairs k cfg src) (cfg := cfg) (.conjLeft done) last credit grade))
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
