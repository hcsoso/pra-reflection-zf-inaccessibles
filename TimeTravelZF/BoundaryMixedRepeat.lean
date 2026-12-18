import TimeTravelZF.BoundaryMixedRights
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

def inputsAt (k : Nat) (policy : Program 3) (g i x p b : Term n) :=
  let src := now k policy g i
  let N := (header g).budget
  Formula.conj (Inputs.passes (check k policy) i g)
    (.conj (Insertion.allowed k src x)
    (.conj (Internal.lower (Frame.fuel src.board) (.numeral 3))
    (.conj (.eq src.grade .one)
      (ChoiceBatch.fresh k N p b .zero src.log src.board 0))))

def commandsAt (k : Nat) (policy driver : Program 3) (g i x p b : Term n) :=
  let j := Ordinary.bump 3 i
  Formula.conj (.eq (action k policy g i) (requestInsert x))
    (.conj (atPair k policy g (.unary .succ i))
    (.conj (atPair k policy g (Ordinary.bump 2 i))
    (.conj (atCall k policy driver g j)
      (.eq (.ternary driver j (reg k policy g j) g) (call k (header g).budget p b)))))

def enterAgain (inputs : Proof Δ (inputsAt k policy (root k c a) i x p b))
    (cmd : Proof Δ (.eq (action k policy (root k c a) i) (requestInsert x))) :
    let g := root k c a
    let j := Term.unary .succ i
    Proof Δ (.conj (carrying k policy g j p b)
      (Internal.lower (Frame.fuel (now k policy g j).board) (.unary .succ .one))) := by
  let g := root k c a
  let src := now k policy g i
  have args := Proof.conjRight inputs
  have bound := Proof.conjRight args
  have link := Proof.conjRight bound
  have issue := insertStep (.conjLeft inputs) cmd (.conjLeft args)
  have spent := Insertion.spent (header g) (Proof.conjLeft args)
  have fuel := Ordinary.spend (Proof.conjLeft spent) (Proof.conjLeft bound)
  have kept := Insertion.preserve (src := src) (header g) x (Proof.conjRight link)
  have transferred := fromIssue (.conjRight issue) (.conjLeft link) kept fuel
  have tests := Proof.conjLeft issue
  exact .conjIntro (.conjIntro tests (.conjIntro (.conjLeft (reached tests))
    (.conjIntro (.conjLeft transferred) (.conjLeft (.conjRight transferred)))))
    (.conjRight (.conjRight transferred))

def finishedAt (k : Nat) (policy : Program 3) (g i p b L : Term n) :=
  let j := Term.unary .succ i
  Formula.conj (pairResult k policy g j)
    (.conj (pairResult k policy g (Ordinary.bump 2 i))
    (.conj (returned k policy g (Ordinary.bump 3 i) p b)
      (rights k policy g j p b L)))

def repeatAt (inputs : Proof Δ (inputsAt k policy (root k c a) i x p b))
    (cmd : Proof Δ (commandsAt k policy driver (root k c a) i x p b))
    (budget : Proof Δ (Internal.lower (header (root k c a)).budget (.unary .succ (.unary .succ L)))) :
    Proof Δ (finishedAt k policy (root k c a) i p b (.unary .succ L)) := by
  have first := enterAgain inputs (.conjLeft cmd)
  have draws := Proof.conjRight cmd
  have next := bothPairs (.conjLeft first) (.conjLeft draws) (.conjLeft (.conjRight draws))
    (.conjRight first)
  have req := Proof.conjRight (Proof.conjRight draws)
  have le := extendBound budget (incBound (incBound (fitOfGap (zeroAdd L))))
  have ret := callRun (.conjRight (.conjRight next)) (.conjLeft req) (.conjRight req) le
  have left := Proof.conjLeft next
  have right := Proof.conjLeft (Proof.conjRight next)
  exact .conjIntro left (.conjIntro right (.conjIntro ret (rightsOf left right ret budget)))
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
