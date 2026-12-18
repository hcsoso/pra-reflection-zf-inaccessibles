import TimeTravelZF.BoundaryHistoryLength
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

/-- A failed check names a bad transition. A compiler can discharge
the whole check by proving the rule at that one bounded index. -/
def localCheck (k : Nat) (g J : Term n) :=
  let i := Inputs.witness (test k) J g
  Formula.imp (Internal.lower J (.unary .succ i)) (localRule k i g)

def allChecked (h : Proof Δ (localCheck k g J)) :
    Proof Δ (Inputs.passes (test k) J g) :=
  Inputs.certify (.impIntro (certify (.impElim (PRA.under _ h) assumeEq)))

def segment (ok : Proof Δ (Inputs.passes (test k) J g))
    (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (extendsBy (row g i).tape (row g J).tape (.binary .sub J i)) :=
  endEq (tapeEq g le.symmEq) (.impElim (lengths k g i (.binary .sub J i))
    ((mapTwo (Inputs.check _) le (.refl _)).eqTrans ok))

def prefixResult (k : Nat) (g J i : Term n) :=
  Formula.conj (accepted k g i)
    (extendsBy (row g i).tape (row g J).tape (.binary .sub J i))

def checkedPrefix (h : Proof Δ (starts k g t)) (check : Proof Δ (localCheck k g J))
    (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (prefixResult k g J i) := by
  have ok := allChecked check
  exact .conjIntro (replay h ok le) (segment ok le)

def checkedPrefixLaw (k : Nat) (g t J i : Term n) :=
  Formula.imp (starts k g t)
    (.imp (localCheck k g J)
    (.imp (Internal.lower J i)
    (prefixResult k g J i)))

set_option maxRecDepth 5000 in
def checkedPrefixInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all
      (checkedPrefixLaw k (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact checkedPrefix
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def completeSegment (h : Proof Δ (starts k g t)) (check : Proof Δ (localCheck k g J))
    (data : Proof Δ (challengeAt k g J x y)) (le : Proof Δ (Internal.lower J i)) :
    Proof Δ (.conj (prefixResult k g J i) (response k g J x y)) :=
  .conjIntro (checkedPrefix h check le) (finish h (allChecked check) data)

def segmentLaw (k : Nat) (g t J i x y : Term n) :=
  Formula.imp (starts k g t)
    (.imp (localCheck k g J)
    (.imp (challengeAt k g J x y)
    (.imp (Internal.lower J i)
    (Formula.conj (prefixResult k g J i) (response k g J x y)))))

set_option maxRecDepth 5000 in
def segmentInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all
      (segmentLaw k (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact completeSegment
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
