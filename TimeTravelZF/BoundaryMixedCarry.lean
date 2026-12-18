import TimeTravelZF.BoundaryMixedPair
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

def carrying (k : Nat) (policy : Program 3) (g i p b : Term n) :=
  let src := now k policy g i
  Formula.conj (Inputs.passes (check k policy) i g)
    (.conj (active k policy g i)
    (.conj (.eq src.grade .one)
      (ChoiceBatch.fresh k (header g).budget p b .zero src.log src.board 0)))

def carry (old : Proof Δ (carrying k policy g i p b))
    (go : Proof Δ (pairResult k policy g i)) :
    Proof Δ (carrying k policy g (.unary .succ i) p b) := by
  have pre := Proof.conjRight (Proof.conjRight old)
  have last := Proof.conjRight go
  have eq := Proof.conjRight last
  have board := Proof.conjRight eq
  have link := (ChoiceBatch.unpack (Proof.conjRight pre)).pay.series .zero 2
  exact .conjIntro (.conjLeft go) (.conjIntro (.conjLeft last)
    (.conjIntro ((Proof.conjLeft (Proof.conjRight board)).eqTrans (.conjLeft pre))
      (link.change (.conjLeft eq) (.conjLeft board)).give))

def bothPairs (old : Proof Δ (carrying k policy g i p b))
    (first : Proof Δ (atPair k policy g i))
    (second : Proof Δ (atPair k policy g (.unary .succ i)))
    (fuel : Proof Δ (Internal.lower (Frame.fuel (now k policy g i).board) (.unary .succ .one))) :
    let j := Term.unary .succ i
    Proof Δ (.conj (pairResult k policy g i)
      (.conj (pairResult k policy g j) (carrying k policy g (.unary .succ j) p b))) := by
  have live := positiveOf (extendBound fuel (incBound (fitOfGap (zeroAdd .one))))
  have left := pairRun (.conjLeft old) (.conjLeft (.conjRight old)) first live
  have mid := carry old left
  have result := Proof.conjRight (Proof.conjRight (Proof.conjRight left))
  have spent := Proof.conjRight (Proof.conjRight (Proof.conjRight result))
  have paid := positiveOf (Ordinary.spend (.conjLeft spent) fuel)
  have right := pairRun (.conjLeft mid) (.conjLeft (.conjRight mid)) second paid
  exact .conjIntro left (.conjIntro right (carry mid right))

def call (k : Nat) (N p b : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  askTrip x z z x .one

def atCall (k : Nat) (policy driver : Program 3) (g i : Term n) :=
  Formula.eq (action k policy g i) (original (.ternary (compile k driver) i (reg k policy g i) g))

def returned (k : Nat) (policy : Program 3) (g i p b : Term n) :=
  let src := now k policy g i
  let dst := now k policy g (.unary .succ i)
  let ref := Insertion.back k (header g) src p b
  Formula.conj (Inputs.passes (check k policy) (.unary .succ i) g)
    (.conj (active k policy g (.unary .succ i))
    (.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade .one) (.eq dst.tape ref.tape)))))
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
