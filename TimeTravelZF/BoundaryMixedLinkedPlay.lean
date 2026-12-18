import TimeTravelZF.BoundaryMixedLinked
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

namespace Linked

def carry (old : Proof Δ (carrying k policy g i x z u j l A B c C D))
    (go : Proof Δ (pairResult k policy g i)) :
    Proof Δ (carrying k policy g (.unary .succ i) x z u j l A B c C D) := by
  have pre := Proof.conjRight (Proof.conjRight old)
  have last := Proof.conjRight go
  have eq := Proof.conjRight last
  have board := Proof.conjRight eq
  have link := (ChoiceBatch.unpack (Proof.conjRight pre)).pay.series .zero 2
  exact .conjIntro (.conjLeft go) (.conjIntro (.conjLeft last)
    (.conjIntro (replaceBound (Proof.conjLeft (Proof.conjRight board)).symmEq (.refl _) (.conjLeft pre))
      (link.change (.conjLeft eq) (.conjLeft board)).give))

def bothPairs (old : Proof Δ (carrying k policy g i x z u j l A B c C D))
    (first : Proof Δ (atPair k policy g i))
    (second : Proof Δ (atPair k policy g (.unary .succ i)))
    (fuel : Proof Δ (Internal.lower (Frame.fuel (now k policy g i).board) (.unary .succ .one))) :
    let next := Term.unary .succ i
    Proof Δ (.conj (pairResult k policy g i)
      (.conj (pairResult k policy g next) (carrying k policy g (.unary .succ next) x z u j l A B c C D))) := by
  have live := positiveOf (extendBound fuel (incBound (fitOfGap (zeroAdd .one))))
  have left := pairRun (.conjLeft old) (.conjLeft (.conjRight old)) first live
  have mid := carry old left
  have result := Proof.conjRight (Proof.conjRight (Proof.conjRight left))
  have spent := Proof.conjRight (Proof.conjRight (Proof.conjRight result))
  have paid := positiveOf (Ordinary.spend (.conjLeft spent) fuel)
  have right := pairRun (.conjLeft mid) (.conjLeft (.conjRight mid)) second paid
  exact .conjIntro left (.conjIntro right (carry mid right))

def fromIssue {dst : Row n}
    (same : Proof Δ (matchesRow dst src))
    (grade : Proof Δ (Internal.lower src.grade .one))
    (link : Proof Δ (ChoiceBatch.linked k N src.log src.board x z u j l A B c C D))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src.board) (.unary .succ .one))) :
    Proof Δ (.conj (Internal.lower dst.grade .one)
      (.conj (ChoiceBatch.linked k N dst.log dst.board x z u j l A B c C D)
        (Internal.lower (Frame.fuel dst.board) (.unary .succ .one)))) := by
  have board := Proof.conjLeft (Proof.conjRight same)
  have ctl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))
  have first := Proof.conjRight (Proof.conjRight (Proof.conjRight same))
  have second := Proof.conjRight (Proof.conjRight (Proof.conjRight first))
  have third := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight second)))
  exact .conjIntro (replaceBound third.symmEq (.refl _) grade)
    (.conjIntro ((ChoiceBatch.unpack link).change (.conjLeft same) board).give
      (replaceBound (mapOne .leftCode ctl).symmEq (.refl _) fuel))

def inputs (k : Nat) (policy : Program 3) (g i o x z u j l A B c C D : Term n) :=
  let src := now k policy g i
  Formula.conj (Inputs.passes (check k policy) i g)
    (.conj (Insertion.allowed k src o)
    (.conj (Internal.lower (Frame.fuel src.board) (.numeral 3))
    (.conj (Internal.lower src.grade .one)
      (ChoiceBatch.linked k (header g).budget src.log src.board x z u j l A B c C D))))

def enterAgain (inputs : Proof Δ (inputs k policy (root k d a) i o x z u j l A B c C D))
    (cmd : Proof Δ (.eq (action k policy (root k d a) i) (requestInsert o))) :
    let g := root k d a
    let next := Term.unary .succ i
    Proof Δ (.conj (carrying k policy g next x z u j l A B c C D)
      (Internal.lower (Frame.fuel (now k policy g next).board) (.unary .succ .one))) := by
  let g := root k d a
  let src := now k policy g i
  have args := Proof.conjRight inputs
  have bound := Proof.conjRight args
  have link := Proof.conjRight bound
  have issue := insertStep (.conjLeft inputs) cmd (.conjLeft args)
  have spent := Insertion.spent (header g) (Proof.conjLeft args)
  have fuel := Ordinary.spend (Proof.conjLeft spent) (Proof.conjLeft bound)
  have kept := Insertion.preserve (src := src) (header g) o (Proof.conjRight link)
  have transferred := fromIssue (.conjRight issue) (.conjLeft link) kept fuel
  have tests := Proof.conjLeft issue
  exact .conjIntro (.conjIntro tests (.conjIntro (.conjLeft (reached tests))
    (.conjIntro (.conjLeft transferred) (.conjLeft (.conjRight transferred)))))
    (.conjRight (.conjRight transferred))

def commands (k : Nat) (policy driver : Program 3) (g i o x z j : Term n) :=
  let t := Ordinary.bump 3 i
  Formula.conj (.eq (action k policy g i) (requestInsert o))
    (.conj (atPair k policy g (.unary .succ i))
    (.conj (atPair k policy g (Ordinary.bump 2 i))
    (.conj (atCall k policy driver g t)
      (.eq (.ternary driver t (reg k policy g t) g) (askTrip x z z j .one)))))

def post (k : Nat) (policy : Program 3) (g i x z u j l A B c C D : Term n) :=
  Formula.conj (pairResult k policy g (.unary .succ i))
    (.conj (pairResult k policy g (Ordinary.bump 2 i))
      (landed k policy g (Ordinary.bump 3 i) x z u j l A B c C D))

def play (old : Proof Δ (inputs k policy (root k d a) i o x z u j l A B c C D))
    (cmd : Proof Δ (commands k policy driver (root k d a) i o x z j))
    (paid : Proof Δ (Internal.lower c (.unary .succ .one))) :
    Proof Δ (post k policy (root k d a) i x z u j l A B c C D) := by
  have one := enterAgain old (Proof.conjLeft cmd)
  have ops := Proof.conjRight cmd
  have two := bothPairs (.conjLeft one) (.conjLeft ops) (.conjLeft (.conjRight ops)) (.conjRight one)
  have use := Proof.conjRight (Proof.conjRight ops)
  exact .conjIntro (.conjLeft two) (.conjIntro (.conjLeft (.conjRight two))
    (linkedReturn (.conjRight (.conjRight two)) (.conjLeft use) (.conjRight use) paid))

end Linked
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
