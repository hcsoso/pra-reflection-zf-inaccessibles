import TimeTravelZF.BoundaryTableNestedLinkedBookCollectGuarded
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Unary
open Path.Retain
open Thin.Raise (tailTrees)
open Path.Retain.Rows (arg)
open Reindex

def physicalPolicy (ρ : Program 2) : Path.Retain.Guarded.Preserved ρ Path.Retain.Check.physical where
  read tree chk := .conjRight (Head.read tree chk)
  make dir tree chk kids :=
    Ledger.Physical.make _ _ (.conjIntro (Path.Retain.Check.physicalEntry dir (.conjLeft (Head.read tree chk))) kids)

def labelPolicy (ρ : Program 2) : Path.Retain.Guarded.Preserved ρ Path.Retain.Check.ledger where
  read tree chk := .conjRight (readTree tree chk)
  make dir tree chk kids :=
    TreeCheck.make _ _ (.conjIntro (Path.Retain.Check.facts dir (.conjLeft (readTree tree chk))) kids)

def rowGuards (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs))
    (live : Proof Δ (Inputs.inRange ctx j)) :
    Proof Δ (Head.guards labels (snapshot k p b)
      (.binary Thin.Raise.program j (arg w a ctx xs cs))) := by
  let s := snapshot k p b
  let f := Env.get ctx j
  let x := Env.get xs j
  let c := Env.get cs j
  have prior := Parametric.Checked.take (Inputs.atRow rows live)
  have tree := Proof.conjLeft prior
  have ph := (Ledger.Physical.testEq s f x c).symmEq.eqTrans (Inputs.atRow (Proof.conjLeft chk) live)
  have tr := (TreeCheck.testEq labels s f x c).symmEq.eqTrans (Inputs.atRow (Proof.conjRight chk) live)
  have dir := RebuildRows.startLift (Δ := Δ) f (owner c) a
  have eq := Thin.Raise.equation (Δ := Δ) j w a ctx xs cs
  exact .conjIntro
    (Path.Retain.Check.change (D := Path.Retain.Check.physical) (key := labels) (s := s) eq
      (Path.Retain.Guarded.preserve (physicalPolicy _) dir tree ph))
    (Path.Retain.Check.change (D := Path.Retain.Check.ledger) (key := labels) (s := s) eq
      (Path.Retain.Guarded.preserve (labelPolicy _) dir tree tr))

def liftChecks (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs)) :
    Proof Δ (checks labels (snapshot k p b) (imageOf Commute.targetLift ctx) xs
      (tailTrees w a ctx xs cs)) := by
  let h := imageOf Commute.targetLift ctx
  let s := snapshot k p b
  let t := tailTrees w a ctx xs cs
  have len := (Proof.conjLeft rows).eqTrans (Cert.Retype.length Commute.targetLift ctx).symmEq
  refine .conjIntro (Inputs.build len (DynamicRows.length _ _ _) (.impIntro ?_))
    (Inputs.build len (DynamicRows.length _ _ _) (.impIntro ?_))
  · let pos := Inputs.witness (Inputs.inspect Ledger.Physical.test) (size h) (Inputs.bundle s h xs t)
    let P := Inputs.inRange h pos
    have live := Cert.Retype.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
    have ok := rowGuards a (PRA.under P rows) (PRA.under P chk) live
    exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
      (DynamicRows.read Thin.Raise.program (arg w a ctx xs cs) live).symmEq
      ((Ledger.Physical.testEq s _ _ _).eqTrans (.conjLeft ok))
  · let pos := Inputs.witness (Inputs.inspect TreeCheck.test) (size h) (Inputs.bundle (pair labels s) h xs t)
    let P := Inputs.inRange h pos
    have live := Cert.Retype.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
    have ok := rowGuards a (PRA.under P rows) (PRA.under P chk) live
    exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
      (DynamicRows.read Thin.Raise.program (arg w a ctx xs cs) live).symmEq
      ((TreeCheck.testEq labels s _ _ _).eqTrans (.conjRight ok))

def openChecks (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 10 d))) :
    let x := Thin.Raise.witness ctx xs d
    let c := Thin.Raise.witness ctx cs d
    Proof Δ (checks labels (snapshot k p b)
      (TreeScan.push d (imageOf Commute.targetLift ctx)) (TreeScan.push (rhs x) xs)
      (TreeScan.push (lhs c) (tailTrees w (lhs x) ctx xs cs))) := by
  have tree := Proof.conjLeft (Shelf.select rows hit)
  have ph := Head.read tree (Ledger.Physical.select (Proof.conjLeft chk) hit)
  have tr := readTree tree (TreeCheck.select (Proof.conjRight chk) hit)
  have tail := liftChecks (lhs (Thin.Raise.witness ctx xs d)) rows chk
  exact .conjIntro (Ledger.Physical.add (.conjLeft tail)
    (.impElim (.conjLeft (.conjRight (.conjRight ph))) (headEq _ _)))
    (TreeCheck.add (.conjRight tail)
    (.impElim (.conjLeft (.conjRight (.conjRight tr))) (headEq _ _)))

end Unary

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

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
