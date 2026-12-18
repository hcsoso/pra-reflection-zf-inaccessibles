import TimeTravelZF.BoundaryRowRoof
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

def liveFuel (k : Nat) (rest : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    let row := here k (SourceBudget.leading rest) g .one
    Proof Δ (nonzeroTerm (Frame.fuel row.board)) := by
  have start := Proof.conjRight
    (Proof.conjLeft (SourceBudget.startFunds (Δ := Δ) k (SourceBudget.leading rest) p))
  have paid := Proof.conjLeft (Proof.conjLeft (Proof.conjRight
    (Proof.conjRight (SourceBudget.step (Δ := Δ) k rest p))))
  have lower := Ordinary.spend paid start
  exact positiveOf (extendBound lower (Ordinary.liftBy 1 (fitOfGap (zeroAdd _))))

def readyToDraw (k : Nat) (rest : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    let row := here k (SourceBudget.leading rest) g .one
    let b := row.board
    Proof Δ (.eq (resultAt k (header g).budget row.tape)
      (.unary .succ (Target.board row.log (fst b) (parts b) (companions b)
        (.unary .succ (charge b)) (pointer b)))) := by
  have ready := Proof.conjLeft (Proof.conjRight (SourceBudget.step (Δ := Δ) k rest p))
  exact (Proof.conjLeft ready).eqTrans (mapOne .succ
    (mapTwo .pairCode (.refl _) (Frame.paid (liveFuel k rest p))))

def supply (k : Nat) (rest : Program 3) (p i : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (SourceBudget.leading rest) g .one
  let b := debit row.board
  let M := (header g).budget
  let x := Term.numeral (n := n) k
  let W := Term.numeral (n := n) (k+1)
  let N := amount (.unary (SourceBudget.fuel k) p)
  let tape := addMove k row.tape .draw (batchCode k b x i)
  Formula.conj (.eq (.binary (game k).legal M tape) .one)
    (.conj (.eq (resultAt k M tape) (.unary .succ (answer k M row.log b x i)))
    (.conj (stage k M row.log b x i)
    (.conj (inBoard k (boardAt k M row.log b x i) (point k b i))
      (belowAt k M row.log b x W (pair .one (pair (.unary .succ N) (indices W))) i))))

def atCut (k : Nat) (rest : Program 3) (p i : Term n) :
    Proof Δ (supply k rest p i) := by
  let g := SourceBudget.input k p
  let row := here k (SourceBudget.leading rest) g .one
  have bank := (liveFacts (Δ := Δ) k rest p).debit
  have run := replay i (readyToDraw k rest p) bank.hx
  have ok := success (header g).budget row.log i bank.hx
  exact .conjIntro (Permanent.legal run) (.conjIntro run (.conjIntro ok
    (.conjIntro (active ok) (bankBelow _ _ _ bank))))

def supplyInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.all (supply k rest (.var 1) (.var 0)))) :=
  .allIntro (.allIntro (atCut k rest _ _))

end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
