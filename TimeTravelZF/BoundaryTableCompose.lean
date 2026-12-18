import TimeTravelZF.BoundaryTableReceive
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

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

def carryAgreement (ar u a d v j z : Term n)
    (old : Proof Δ (Travel.Agreement.agrees (paged past k b) x y)) :
    Proof Δ (Travel.Agreement.agrees (Paste.state k ar u b (Travel.fields a d v j z))
      (Merge.image k u x) (Merge.image k u y)) := by
  let q := Travel.fields a d v j z
  have len := Prefix.Check.countEq (Δ := Δ) past k b
  have hx := rightBound u q (replaceBound len (.refl _) (Proof.conjLeft old))
  have hy := rightBound u q (replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight old)))
  have hit := changeMem (mapOne .leftCode (Prefix.Check.graphEq past k b).symmEq)
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight old)))
  have fwd := glueStep hx hy (rightLink k u a d v j z hit)
  have eq := changeMem ((mapOne .leftCode (Paste.diagramEq (Δ := Δ) k ar u b q)).eqTrans
    (Grid.satEq _ _ _)) fwd
  have sym := Proof.conjLeft (Proof.conjRight (Paste.physical (Δ := Δ) k ar u b q))
  have newLen := (Paste.sizeEq (Δ := Δ) k ar u b q).symmEq
  exact .conjIntro (replaceBound newLen (.refl _) hx)
    (.conjIntro (replaceBound newLen (.refl _) hy) (.conjIntro eq (Ledger.Floyd.Symmetry.read sym eq)))

def carryRows (ar u a d v j z : Term n)
    (old : Proof Δ (Rows.done (paged past k b) h x y)) :
    Proof Δ (Rows.done (Paste.state k ar u b (Travel.fields a d v j z)) h
      (translated k u x) (translated k u y)) := by
  have ex := Proof.conjLeft old
  have ey := Proof.conjLeft (Proof.conjRight old)
  refine Inputs.build ((View.mappedSize (Machine.Trip.shift k) x (Merge.count u)).eqTrans ex)
    ((View.mappedSize (Machine.Trip.shift k) y (Merge.count u)).eqTrans ey) (.impIntro ?_)
  exact Inputs.change (.refl _) (OrdinaryCall.Copy.slotEq k u (PRA.under _ ex) assumeEq)
    (OrdinaryCall.Copy.slotEq k u (PRA.under _ ey) assumeEq)
    (Rows.encode (carryAgreement ar u a d v j z (Rows.decode (Inputs.atRow (PRA.under _ old) assumeEq))))

def composeRows (closed : Proof Δ (Ledger.Floyd.boardClosed s))
    (old : Proof Δ (Rows.done s h x y)) (recv : Proof Δ (Rows.done s h z y)) :
    Proof Δ (Rows.done s h x z) := by
  refine Inputs.build (.conjLeft old) (.conjLeft recv) (.impIntro ?_)
  exact Rows.encode (Ledger.Seal.LeftPlan.chain (PRA.under _ closed)
    (Rows.decode (Inputs.atRow (PRA.under _ old) assumeEq))
    (ByTable.reverseEdge (Rows.decode (Inputs.atRow (PRA.under _ recv) assumeEq))))

def changeRows (eq : Proof Δ (.eq t s)) (old : Proof Δ (Rows.done s h x y)) :
    Proof Δ (Rows.done t h x y) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact Rows.encode (changeAgreement (PRA.under _ eq)
    (Rows.decode (Inputs.atRow (PRA.under _ old) assumeEq)))

def secondReturn (eq : Proof Δ (.eq t (Paste.state k ar u b (Travel.fields a d v j z))))
    (old : Proof Δ (Rows.done (paged past k b) h m y))
    (recv : Proof Δ (Rows.done t h h (translated k u y))) :
    Proof Δ (Rows.done t h (translated k u m) h) :=
  changeRows eq (composeRows (.conjLeft (Paste.physical _ _ _ _ _))
    (carryRows ar u a d v j z old) (changeRows eq.symmEq recv))

end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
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
