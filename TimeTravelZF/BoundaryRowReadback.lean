import TimeTravelZF.BoundaryRowIdentity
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

open Travel.Inputs.Archive.Links (evidencePair)

/-- A copied row need not have the original base. Its accepted chain
determines the suffix used for both the member and the row witness. -/
def chooseLower (phys : Proof Δ (Ledger.Floyd.physical s))
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (row : Proof Δ (rowValue L s u x j))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    let z := tagTerm 1 (Row.retained i x)
    Proof Δ (.conj (membership L s (Row.selected i x) u z) (.eq (Row.level z) i)) := by
  have h := Proof.conjLeft row
  have pathOk := Proof.conjRight row
  have edge := Proof.conjLeft (TraceOrder.earlier phys diag (.conjLeft h) pathOk lt)
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjLeft h))
  exact .conjIntro (buildMember edge (Ledger.retainedMember (Ledger.Subject.tag h) eq lt)
    (TraceOrder.earlierPayload phys diag h pathOk lt)) (Ledger.levelOf (Ledger.retainedTrace eq lt))

def bankAnswer (L s u z : Term n) :=
  Formula.conj (rowValue L s u (Row.chain z) (Row.level z))
    (.eq (.unary (Aux.Replay.Numeric.rowValue false) z)
      (tagTerm 4 (pair (Row.level z) (Row.chain z))))

def rowAnswer (L s u z j : Term n) :=
  Formula.conj (rowValue L s u (Row.chain z) (Row.level z))
    (.conj (Internal.lower j (.unary .succ (Row.level z)))
      (.eq (.unary (Aux.Replay.Numeric.rowValue true) z)
        (tagTerm 4 (pair (Row.level z) (evidencePair (tagTerm 0 .zero) (Row.chain z))))))

def extractBank (tag : Proof Δ (Ledger.tagged L s v Ledger.bank))
    (h : Proof Δ (membership L s u v z)) : Proof Δ (bankAnswer L s u z) :=
  .conjIntro (bankRead tag h) (Row.value false z)

def extractRow (target : Proof Δ (rowValue L s v x j))
    (h : Proof Δ (membership L s u v z)) : Proof Δ (rowAnswer L s u z j) := by
  have ok := rowRead (Ledger.Subject.tag (.conjLeft target)) h
  exact .conjIntro (.conjLeft ok) (.conjIntro (.conjRight ok) (Row.value true z))

def unique (h : Proof Δ (Ledger.tagged L s u a)) (g : Proof Δ (Ledger.tagged L s u r)) :
    Proof Δ (.eq a r) :=
  (Inputs.value (Proof.conjRight h)).symmEq.eqTrans (Inputs.value (.conjRight g))

def uniqueIndex (h : Proof Δ (rowValue L s u x i)) (g : Proof Δ (rowValue L s u y j)) :
    Proof Δ (.eq i j) := by
  have eq := unique (Ledger.Subject.tag (.conjLeft h)) (Ledger.Subject.tag (.conjLeft g))
  exact (Script.Scan.tailEq _ _).symmEq.eqTrans ((Ledger.tailEqOf eq).eqTrans (Script.Scan.tailEq _ _))

def exclusive (tag : Proof Δ (Ledger.tagged L s u Ledger.bank))
    (h : Proof Δ (rowValue L s u x i)) : Proof Δ .falsum := by
  have eq := unique tag (Ledger.Subject.tag (.conjLeft h))
  have bad := (headEq _ _).symmEq.eqTrans ((Ledger.headEqOf eq).eqTrans (headEq _ _))
  exact .impElim (Travel.Anchor.distinct 2 3 (by decide)) bad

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
