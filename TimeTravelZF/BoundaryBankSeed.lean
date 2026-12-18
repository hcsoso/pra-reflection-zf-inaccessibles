import TimeTravelZF.BoundaryLaunchInput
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


/-- The tape stores the last birth at its head. Both roofs have level
zero, independently of the later reserve level. -/
def births (k : Nat) : Term n :=
  cell (Permanent.insert (.numeral (k+1))) (batch .zero)

def tape (k : Nat) : Term n := addMove k .zero .draw (births k)
def before (k : Nat) (N : Term n) := Permanent.second k N .zero
def priorPages (k : Nat) (N : Term n) := pages k N .zero
def log (k : Nat) (N : Term n) := savedPage (priorPages k N) (before k N)
def board (k : Nat) (N : Term n) :=
  afterBirth k (.unary .succ N) (priorPages k N) (before k N) .one
    (insertLabel k (before k N) (.numeral (k+1)))

def atW (k : Nat) (N : Term n) : Proof Δ (inBoard k (before k N) (.numeral (k+1))) :=
  replaceBound (secondWidth _ _ _).symmEq (.refl _) (withinSelf (.numeral (k+2)))

def draw (k : Nat) (N : Term n) :
    let M := Term.unary .succ N
    Proof Δ (.eq (.ternary (Machine.drawCode k) M (.unary (Machine.init k) M) (births k))
      (.unary .succ (pair (log k N) (board k N)))) := by
  let M := Term.unary .succ N
  have hi : Proof Δ (Internal.lower (.numeral k) .zero) := fitOfGap (zeroAdd _)
  have h := Target.start (Δ := Δ) (Machine.birthCode k) M (pair .zero (opening k N))
  have f := Permanent.step (k := k) h (roofPlan _ hi)
  have s := Permanent.step f (roofPlan _ hi)
  have last := Permanent.step s (insertPlan (atW k N))
  exact (mapThree (Machine.drawCode k) (.refl M) (init k M) (.refl _)).eqTrans
    (Permanent.finish (p := .zero) (d := .zero) (g := Permanent.table k M)
      (m := .zero) (c := N) (j := .zero) last)

def result (k : Nat) (N : Term n) :
    Proof Δ (.eq (resultAt k (.unary .succ N) (tape k))
      (.unary .succ (pair (log k N) (board k N)))) :=
  Permanent.advance .draw (Deduction.empty (Machine.init k) (moves k) N) (draw k N)

def sizeEq (k : Nat) (N : Term n) :
    Proof Δ (.eq (width k (board k N)) (.numeral (k+3))) :=
  (widthAfter _ _ _ _ _ _ _ _).eqTrans (mapOne .succ (secondWidth _ _ _))

def controlsEq (k : Nat) (N : Term n) :
    Proof Δ (.eq (controls (board k N)) (pair N .zero)) :=
  (controlEq (afterEq _ _ _ _ _ _ _ _)).eqTrans
    (batchPaid k (.unary .succ N) .zero .zero (Permanent.table k (.unary .succ N))
      .zero N .zero .zero 2)

def valid (k : Nat) (N : Term n) : Proof Δ (Identity.state k (log k N) (board k N)) :=
  Identity.append (.unary .succ N) .one (level k (before k N) (.numeral (k+1))) .zero
    (.binary (Machine.insertEdges k) (before k N) (.numeral (k+1))) (Identity.twoRoofs k N .zero)

end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
