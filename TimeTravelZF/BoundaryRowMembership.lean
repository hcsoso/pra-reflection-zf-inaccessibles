import TimeTravelZF.BoundaryRowPhysical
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

namespace Prefix
variable {P Q Y Z : Term n}

namespace Check
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open Travel.Birth (count boundedEdge diagram)
open Ledger.Seal
variable (ar : Term n)

open Travel.Agreement.ProofTree.Depth

def rowValue (L s u x i : Term n) :=
  Formula.conj (Ledger.Subject.valid L s u x i) (TraceOrder.valid s u x)

def membership (L s u v z : Term n) :=
  Formula.conj (boundedEdge s u v)
    (.conj (Ledger.Member.valid L s u v z) (TraceOrder.valid s u (Row.chain z)))

def buildMember (edge : Proof Δ (boundedEdge s u v))
    (ok : Proof Δ (Ledger.member L s v z)) (payload : Proof Δ (TraceOrder.payload L s u z)) :
    Proof Δ (membership L s u v z) :=
  .conjIntro edge (.conjIntro (Ledger.Member.introduce ok (.conjLeft payload)) (.conjRight payload))

def bankRead (tag : Proof Δ (Ledger.tagged L s v Ledger.bank))
    (h : Proof Δ (membership L s u v z)) :
    Proof Δ (rowValue L s u (Row.chain z) (Row.level z)) :=
  .conjIntro (.conjRight (Ledger.Member.bankRead tag (.conjLeft (.conjRight h))))
    (.conjRight (.conjRight h))

def rowRead (tag : Proof Δ (Ledger.tagged L s v (Ledger.row j)))
    (h : Proof Δ (membership L s u v z)) :
    Proof Δ (.conj (rowValue L s u (Row.chain z) (Row.level z))
      (Internal.lower j (.unary .succ (Row.level z)))) := by
  have read := Ledger.Member.rowRead tag (.conjLeft (.conjRight h))
  exact .conjIntro (.conjIntro (.conjRight (.conjLeft read)) (.conjRight (.conjRight h)))
    (.conjRight read)

def rowAt (M j : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (rowValue (tags L j) (paged ar k (boardAt k M p b x j)) (point k b j)
      (trace (width k b) j) j) :=
  .conjIntro (subject (block ar M j hx al)) (path ar M j hx al)

def bankPayload (v a j : Term n) := tagTerm 1 (TreeScan.push v (Bank.trace a j))

def intoBank (tag : Proof Δ (Ledger.tagged L s v Ledger.bank))
    (edge : Proof Δ (boundedEdge s u v)) (row : Proof Δ (rowValue L s u (trace a j) j)) :
    Proof Δ (membership L s u v (bankPayload v a j)) :=
  buildMember edge (Ledger.pushMember tag _) (TraceOrder.packPayload v (.conjLeft row) (.conjRight row))

def prefixPayload (a j i : Term n) := tagTerm 1 (Row.retained i (trace a j))

def lowerMember (phys : Proof Δ (Ledger.Floyd.physical s))
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (row : Proof Δ (rowValue L s u (trace a j) j))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (membership L s (Row.selected i (trace a j)) u (prefixPayload a j i)) := by
  have h := Proof.conjLeft row
  have pathOk := Proof.conjRight row
  have edge := Proof.conjLeft (TraceOrder.earlier phys diag (.conjLeft h) pathOk lt)
  exact buildMember edge (Ledger.retainedMember (Ledger.Subject.tag h)
    (Script.Scan.tailEq _ _) lt) (TraceOrder.earlierPayload phys diag h pathOk lt)

def selected (a : Term n) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (.eq (Row.selected i (trace a j)) (.binary .add a i)) :=
  Ledger.selectedIndex (Script.Scan.tailEq _ _) lt

def prefixLevel (a : Term n) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (.eq (Row.level (prefixPayload a j i)) i) :=
  Ledger.levelOf (Ledger.retainedTrace (Script.Scan.tailEq _ _) lt)

def bankLevel (v a j : Term n) : Proof Δ (.eq (Row.level (bankPayload v a j)) j) :=
  Ledger.levelOf ((Ledger.tailEqOf (Script.Scan.tailEq _ _)).eqTrans (Script.Scan.tailEq _ _))

end Check
end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
