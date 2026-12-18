import TimeTravelZF.BoundaryRowView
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

def entryOf (ok : Proof Δ (link k P B L u (point k b i) (dot d .zero t c h) t (label i) q)) :
    Proof Δ (Ledger.Block.entry L (paged ar k B) (width k b) i) :=
  .conjIntro (live ar (.conjLeft (.conjRight ok))) (linkTag ar ok)

def changeEntry (eq : Proof Δ (.eq i j))
    (entry : Proof Δ (Ledger.Block.entry L s a i)) :
    Proof Δ (Ledger.Block.entry L s a j) :=
  by
    have test := Ledger.Block.give entry
    have hit := (mapTwo Ledger.Block.test eq.symmEq (.refl (Ledger.Block.config L s a))).eqTrans test
    rw [← Ledger.Block.inst]
    exact (Inputs.Test.correct _ Ledger.Block.free).take
      ((Ledger.Block.equation _ _ _ _).symmEq.eqTrans hit)

def readIndex (M : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p))
    (le : Proof Δ (Internal.lower j i)) :
    Proof Δ (Ledger.Block.entry (tags L j) (paged ar k (boardAt k M p b x j)) (width k b) i) := by
  let A := Formula.eq i .zero
  let D := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := A) (Q := D) (zeroCases i) ?_ ?_
  · have eq : Proof (A :: Δ) A := assumeEq
    exact changeEntry eq.symmEq (entryOf ar (retain (PRA.under A hx)
      (fitOfGap (zeroAdd j)) (initialLink M (PRA.under A hx) (PRA.under A al))))
  · have eq : Proof (D :: Δ) D := assumeEq
    exact changeEntry eq.symmEq (entryOf ar (retain (PRA.under D hx)
      (replaceBound (.refl _) eq (PRA.under D le))
      (successorLink M _ (PRA.under D hx) (PRA.under D al))))

def block (M j : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (Ledger.Block.valid (tags L j) (paged ar k (boardAt k M p b x j)) (width k b) j) :=
  Inputs.certify (.impIntro (Ledger.Block.give
    (readIndex ar M (PRA.under _ hx) (PRA.under _ al) (Ordinary.spend (.refl _) assumeEq))))

def steps (M j : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (Steps.valid (paged ar k (boardAt k M p b x j)) (width k b) j) :=
  Inputs.certify (.impIntro (Steps.give (linkEdge ar
    (retain (PRA.under _ hx) assumeEq (successorLink M _ (PRA.under _ hx) (PRA.under _ al))))))

def trace (a i : Term n) := tagTerm 1 (Bank.trace a i)

def subject (h : Proof Δ (Ledger.Block.valid L s a i)) :
    Proof Δ (Ledger.Subject.valid L s (.binary .add a i) (trace a i) i) :=
  Ledger.Subject.change ((Ledger.headEqOf (Script.Scan.tailEq _ _)).eqTrans (headEq _ _))
    (.refl _) (.refl _) (Ledger.Subject.actual
      (Ledger.Chain.make (headEq _ _) (Script.Scan.tailEq _ _) h))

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
