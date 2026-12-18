import TimeTravelZF.BoundaryRowTests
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

def closedAt (eq : Proof Δ (.eq B (put k M p b c x))) :
    let spec := insertLabel k b x
    let dst := enlarged k M p b c spec
    Proof Δ (.eq (Travel.Birth.count (paged ar k B)) (width k dst)) ×
    Proof Δ (.eq (Travel.Birth.diagram (paged ar k B))
      (sat (width k dst) (glue M p b c spec) (cat (arrows M p b c spec) (automatic k dst)))) := by
  let i := level k b x
  let e := Term.binary (Machine.insertEdges k) b x
  have w := (mapOne (Machine.width k) eq).eqTrans
    ((widthAfter _ _ _ _ _ _ _ _).eqTrans (newWidth k M p b c i .zero e).symmEq)
  have board := eq.eqTrans (afterEq k M p b c i .zero e)
  have graph := (mapOne .leftCode ((mapOne .rightCode board).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  exact ⟨(countEq ar _ _).eqTrans w, (graphEq ar _ _).eqTrans (graph.eqTrans (Permanent.closeEq _ _ _ _))⟩

def lastPut {R : Formula n} (M p i : Term n) (hx : Proof Δ (inBoard k b x))
    (both : ∀ {A : Formula n} {P B c y : Term n},
      Proof (A :: Δ) (.eq (boardAt k M p b x i) (put k M P B c y)) → Proof (A :: Δ) R) :
    Proof Δ R := by
  let A := Formula.eq i .zero
  let D := Formula.eq i (.unary .succ (.unary .pred i))
  refine casesOf (P := A) (Q := D) (zeroCases i) ?_ ?_
  · exact both ((boardChange k M p b x (assumeEq : Proof (A :: Δ) A)).eqTrans
      (rightField (readBack (firstOutput M p (PRA.under A hx)))))
  · exact both ((boardChange k M p b x (assumeEq : Proof (D :: Δ) D)).eqTrans
      (rightField (readBack (nextOutput (success M p (.unary .pred i) (PRA.under D hx))))))

def physical (M p i : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Ledger.Floyd.physical (paged ar k (boardAt k M p b x i))) :=
  lastPut M p i hx fun eq => Ledger.Floyd.physicalAt (closedAt ar eq).1 (closedAt ar eq).2

def diagonal (M p i : Term n) (hx : Proof Δ (inBoard k b x)) :
    Travel.Agreement.ProofTree.Depth.Diagonal Δ (paged ar k (boardAt k M p b x i)) := by
  intro y hy
  refine lastPut M p i hx ?_
  intro A P B c z eq
  have ok := closedAt ar eq
  have pos := PRA.under A hy
  have diag := changeMem (mapOne .leftCode ok.2)
    (Grid.reflexive _ _ (replaceBound ok.1 (.refl _) pos))
  exact .conjIntro pos (.conjIntro pos (.conjIntro diag diag))

def path (M j : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (TraceOrder.valid (paged ar k (boardAt k M p b x j)) (point k b j)
      (trace (width k b) j)) :=
  TraceOrder.pack (Script.Scan.tailEq _ _) (steps ar M j hx al)
    (Ledger.Physical.forward (diagonal ar M p j hx (live ar (active (success M p j hx)))))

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
