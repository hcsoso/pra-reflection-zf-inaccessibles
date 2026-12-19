import TimeTravelZF.BoundaryTableNestedBankOnly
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace RowAnchor
open Ledger.Seal
open Travel.Birth (boundedEdge)
open Prefix.Check (rowValue)
def base (y j : Term n) := Term.binary .sub y j
def path (y j : Term n) := Prefix.Check.trace (base y j) j

/-- A physical row ends at the point being queried. Its base need
not agree with the one in the incoming proof tree. -/
def valid (k : Nat) (labels s y j : Term n) :=
  let d := base y j
  Formula.conj (.eq (plus d j) y)
    (.conj (Internal.lower d (.numeral k))
    (.conj (Ledger.Block.valid labels s d j) (Steps.valid s d j)))

def pack (eq : Proof Δ (.eq (plus d j) y)) (start : Proof Δ (Internal.lower d (.numeral k)))
    (rows : Proof Δ (Ledger.Block.valid labels s d j))
    (edges : Proof Δ (Steps.valid s d j)) : Proof Δ (valid k labels s y j) := by
  have e : Proof Δ (.eq (base y j) d) :=
    (mapTwo .sub eq.symmEq (.refl _)).eqTrans (cancelAdd _ _)
  exact .conjIntro ((mapTwo .add e (.refl _)).eqTrans eq)
    (.conjIntro (replaceBound e.symmEq (.refl _) start)
    (.conjIntro ((mapTwo (Inputs.check Ledger.Block.test) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) e))).eqTrans rows)
      ((mapTwo (Inputs.check Steps.test) (.refl _) (mapTwo .pairCode (.refl _) e)).eqTrans edges)))

def birth (ar M j : Term n) (hx : Proof Δ (inBoard k b x))
    (start : Proof Δ (Internal.lower (width k b) (.numeral k)))
    (al : Proof Δ (BankSeed.aligned labels p)) :
    Proof Δ (valid k (Prefix.tags labels j) (Prefix.Check.paged ar k (boardAt k M p b x j))
      (Numerals.point k b j) j) :=
  pack (.refl _) start (Prefix.Check.block ar M j hx al) (Prefix.Check.steps ar M j hx al)

def copy (u q : Term n) (old : Proof Δ (valid k labels (Prefix.Check.paged ar k b) y j)) :
    Proof Δ (valid k labels (Paste.state k ar u b q) (Merge.image k u y) j) := by
  have start := Proof.conjLeft (Proof.conjRight old)
  have data := Proof.conjRight (Proof.conjRight old)
  have point := Paste.pointEq u j start
  have eq := (mapTwo (Machine.Trip.shift k) (Proof.conjLeft old) (Proof.refl (Merge.count u)))
  exact pack (point.symmEq.eqTrans eq)
    (extendBound (fitOfGap (addComm _ _)) start)
    (Paste.block u q start (.conjLeft data)) (Paste.steps u q start (.conjRight data))

def recover (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (old : Proof Δ (valid k labels s y j)) : Proof Δ (rowValue labels s y (path y j) j) := by
  have data := Proof.conjRight (Proof.conjRight old)
  have eq := Proof.conjLeft old
  have sub := Ledger.Subject.change eq (.refl _) (.refl _) (Prefix.Check.subject (Proof.conjLeft data))
  exact .conjIntro sub (TraceOrder.pack (Script.Scan.tailEq _ _) (.conjRight data)
    (TraceOrder.sameAt eq.symmEq (.refl _) (Ledger.Physical.forward (diag (.conjLeft (.conjRight sub))))))

def earlier (phys : Proof Δ (Ledger.Floyd.physical s))
    (diag : Travel.Agreement.ProofTree.Depth.Diagonal Δ s)
    (old : Proof Δ (valid k labels s y j)) (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    let x := path y j
    let z := tagTerm 1 (Depth.Row.retained i x)
    Proof Δ (.conj (Prefix.Check.membership labels s (Depth.Row.selected i x) y z)
      (.eq (Depth.Row.level z) i)) :=
  Prefix.Check.chooseLower phys diag (recover diag old) lt

end RowAnchor

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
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
