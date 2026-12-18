import TimeTravelZF.BoundaryGeneratePolicy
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

/-- Extract the tape directly from the running registers. The program
takes only the current index and the original packet. -/
def tapeCode (k : Nat) (policy : Program 3) : Program 2 :=
  rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ (stream k policy))))

def tape (k : Nat) (policy : Program 3) (g i : Term n) :=
  Term.binary (tapeCode k policy) i g

def tapeRead (k : Nat) (policy : Program 3) (g : Term n) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (.eq (tape k policy g i) (row (table k policy g J) i).tape) := by
  let ys := args i g
  exact unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys
    (unaryComp .rightCode (stream k policy) ys (wordEq k policy g le).symmEq)))

def coherence (ok : Proof Δ (Inputs.passes (checkCode k policy) J g))
    (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (extendsBy (tape k policy g i) (tape k policy g J) (.binary .sub J i)) := by
  have seg := segment (allChecked (localProof ok)) le
  have hit := endEq (tapeRead k policy g (withinSelf J)) seg
  have e := tapeRead k policy g le
  exact .conjIntro ((Proof.conjLeft hit).eqTrans e.symmEq)
    ((Proof.conjRight hit).eqTrans (mapTwo .add (mapOne Lists.size e.symmEq) (.refl _)))

def legalAt (pre : Proof Δ (incoming k (fst g) (prior g)))
    (ok : Proof Δ (Inputs.passes (checkCode k policy) J g)) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (.eq (.binary (game k).legal (header g).budget (tape k policy g i)) .one) := by
  have accepted := checkedPrefix (initial policy J pre) (localProof ok) le
  have top : Proof Δ (.eq (fst (table k policy g J)) (fst g)) := pairFields.left _ _
  have budget := mapOne .leftCode (mapOne .leftCode top)
  exact (mapTwo (game k).legal budget.symmEq (tapeRead k policy g le)).eqTrans
    (.conjLeft (.conjLeft accepted))

def prefixClaim (k : Nat) (policy : Program 3) (g J i : Term n) :=
  Formula.conj (.eq (.binary (game k).legal (header g).budget (tape k policy g i)) .one)
    (extendsBy (tape k policy g i) (tape k policy g J) (.binary .sub J i))

def run (pre : Proof Δ (incoming k (fst g) (prior g)))
    (ok : Proof Δ (Inputs.passes (checkCode k policy) J g)) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (prefixClaim k policy g J i) := .conjIntro (legalAt pre ok le) (coherence ok le)

def runLaw (k : Nat) (policy : Program 3) (g J i : Term n) :=
  Formula.imp (incoming k (fst g) (prior g))
    (.imp (Inputs.passes (checkCode k policy) J g)
    (.imp (Internal.lower J i)
    (prefixClaim k policy g J i)))

set_option maxRecDepth 5000 in
def runInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all
      (runLaw k policy (.var 2) (.var 1) (.var 0))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact run
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def closePair (pre : Proof Δ (incoming k (fst g) (prior g)))
    (ok : Proof Δ (Inputs.passes (checkCode k policy) J g))
    (data : Proof Δ (challengeAt k (table k policy g J) J x y)) :
    Proof Δ (response k (table k policy g J) J x y) :=
  finish (initial policy J pre) (allChecked (localProof ok)) data

def closePairLaw (k : Nat) (policy : Program 3) (g J x y : Term n) :=
  Formula.imp (incoming k (fst g) (prior g))
    (.imp (Inputs.passes (checkCode k policy) J g)
    (.imp (challengeAt k (table k policy g J) J x y)
    (response k (table k policy g J) J x y)))

set_option maxRecDepth 5000 in
def closePairInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all
      (closePairLaw k policy (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact closePair
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
