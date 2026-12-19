import TimeTravelZF.BoundaryTableNestedBankRowPaste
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
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge syncSaved)

def same (k : Nat) (p P b : Term n) : Ledger.Stay.Prefix (snapshot k p b) (snapshot k P b) :=
  fun h => (mapTwo Lists.lookup (Saved.sameDots _ _ _ _) (.refl _)).eqTrans h

def edgeAt (P : Term n) (h : Proof Δ (boundedEdge (snapshot k p b) x y)) :
    Proof Δ (boundedEdge (snapshot k P b) x y) := by
  have data := unpackEdge h
  exact projectEdge P (.conjLeft data) (.conjLeft (.conjRight data)) (.conjRight (.conjRight data))

def changeArchive (P : Term n) (old : Proof Δ (allRows k labels (snapshot k p b))) :
    Proof Δ (allRows k labels (snapshot k P b)) := by
  refine build ?_
  intro A y live
  let s := snapshot k P b
  let B := Ledger.tagged labels s y (Ledger.row (height labels s y))
  have hit : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have rel := Ledger.Stay.rel (same k P p b) live
  have pos := Ledger.Stay.bound (same k P p b) live
  have src := obtainRow (PRA.under B (PRA.under A old)) (PRA.under B pos)
    (Ledger.moveTag (PRA.under B rel) hit)
  exact .impIntro (transport (fun h => h) (same k p P b) (fun h => edgeAt P h) src)

def retract (more : Ledger.Extends labels L) (sync : Proof Δ (Ledger.Stay.synced labels s))
    (live : Proof Δ (validAt (Travel.Birth.count s) y))
    (hit : Proof Δ (Ledger.tagged L s y z)) : Proof Δ (Ledger.tagged labels s y z) := by
  have slot := Inputs.available (Ledger.nameBound (Proof.conjLeft sync) (.conjRight sync) live)
  have eq := (Inputs.value (more slot)).symmEq.eqTrans (Inputs.value (.conjRight hit))
  exact .conjIntro (.conjLeft hit) (slot.eqTrans (mapOne .succ eq))

def extend (more : Ledger.Extends labels L) (sync : Proof Δ (Ledger.Stay.synced labels s))
    (old : Proof Δ (allRows k labels s)) : Proof Δ (allRows k L s) := by
  refine build ?_
  intro A y live
  let B := Ledger.tagged L s y (Ledger.row (height L s y))
  have tag := retract more (PRA.under B (PRA.under A sync)) (PRA.under B live)
    (show Proof (B :: A :: Δ) B from .logical (.premise .zero))
  have src := obtainRow (PRA.under B (PRA.under A old)) (PRA.under B live) tag
  exact .impIntro (transport more (fun h => h) (fun h => h) src)

def longer (more : Ledger.Extends labels L) (len : Proof Δ (.eq (size labels) (size p)))
    (pos : Proof Δ (Inputs.inRange p .zero)) (id : Proof Δ (Identity.board k p b))
    (old : Proof Δ (board k labels b)) : Proof Δ (board k L b) :=
  changeArchive .zero (extend more (syncSaved len pos id) (changeArchive p old))

def charge (old : Proof Δ (board k labels b)) : Proof Δ (board k labels (debit b)) := by
  refine build ?_
  intro A y live
  let s := snapshot k .zero (debit b)
  let B := Ledger.tagged labels s y (Ledger.row (height labels s y))
  have h := replaceBound (Prefix.Check.countEq (Supply.archive k .zero) k (debit b)) (.refl _) live
  have pos := Prefix.Check.live (Supply.archive k .zero)
    (show Proof (A :: Δ) (inBoard k b y) from replaceBound (Frame.debitWidth k b) (.refl _) h)
  have rel := Ledger.Stay.rel (fun h => Preserve.debitDot h) pos
  have tag := Ledger.moveTag (Ledger.reverse (PRA.under B rel))
    (show Proof (B :: A :: Δ) B from .logical (.premise .zero))
  exact .impIntro (debitRow (obtainRow (PRA.under B (PRA.under A old)) (PRA.under B pos) tag))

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
