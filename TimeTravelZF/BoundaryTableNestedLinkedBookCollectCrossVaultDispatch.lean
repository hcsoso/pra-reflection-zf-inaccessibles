import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossVaultFive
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
open Left.Register (papers localData clauses)
open Answer.Queue (decision supported pairStep stepFive updateCall pickThree pickLater loop)

def strong (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t : Term n) :=
  state k init (Driver.dispatch k) (Driver.tailAt k rest) (Driver.response k)
    (decision k fallback) scanner a table t

def savePair (right : Bool)
    (old : Proof Δ (strong k init rest fallback scanner a table t))
    (which : Proof Δ (Left.Register.modeAt (if right then 4 else 3) t))
    (eq : Proof Δ (.eq u (.binary (Answer.Queue.pairStep right k init rest fallback) a t))) :
    Proof Δ (savedAt k (Driver.policyFor k init rest (decision k fallback)) a u) := by
  have code := Left.Register.execute (Δ := Δ) right k init (Cutting.ticket k)
    (Driver.tailAt k rest) Driver.hold (decision k fallback) a t
  refine move (eq.eqTrans code).symmEq ?_
  cases right
  · exact saveLeft (other := Cutting.ticket k) (alternate := Driver.hold)
      (.conjLeft old) (.conjRight old) (.conjLeft which) (.conjRight which)
  · exact saveRight (other := Cutting.ticket k) (alternate := Driver.hold)
      (.conjLeft old) (.conjRight old) (.conjLeft which) (.conjRight which)

def saveCall
    (old : Proof Δ (strong k init rest fallback scanner a table t))
    (cases : Proof Δ (supported t)) :
    Proof Δ (savedAt k (Driver.policyFor k init rest (decision k fallback)) a
      (.binary (updateCall k init rest fallback) a t)) := by
  let L := Answer.Queue.pairStep false k init rest fallback
  let R := Answer.Queue.pairStep true k init rest fallback
  let C := stepFive k init rest fallback
  refine casesOf cases ?_ ?_
  · have tag : Proof (Left.Register.modeAt 3 t :: Δ) (Left.Register.modeAt 3 t) := .logical (.premise .zero)
    exact savePair false (PRA.under _ old) tag (pickThree a L R C (.conjRight tag))
  · have rest₀ := PRA.under (Formula.imp (Left.Register.modeAt 4 t).neg (Left.Register.modeAt 5 t)) old
    refine casesOf (P := Left.Register.modeAt 4 t) (Q := Left.Register.modeAt 5 t)
      (.logical (.premise .zero)) ?_ ?_
    · have tag : Proof (Left.Register.modeAt 4 t :: Formula.imp (Left.Register.modeAt 4 t).neg (Left.Register.modeAt 5 t) :: Δ) (Left.Register.modeAt 4 t) :=
        .logical (.premise .zero)
      exact savePair true (PRA.under _ rest₀) tag
        ((pickLater (j := 0) a L R C (.conjRight tag)).eqTrans (zeroBranch _ _))
    · have tag : Proof (Left.Register.modeAt 5 t :: Formula.imp (Left.Register.modeAt 4 t).neg (Left.Register.modeAt 5 t) :: Δ) (Left.Register.modeAt 5 t) :=
        .logical (.premise .zero)
      have state₀ := PRA.under (Left.Register.modeAt 5 t) rest₀
      have h := saveFive (Proof.conjLeft state₀) (Proof.conjRight state₀) (Proof.conjLeft tag) (Proof.conjRight tag)
      have eq := (pickLater (j := 1) a L R C (Proof.conjRight tag)).eqTrans (succBranch _ _ _)
      have code := Answer.Queue.substFive (Path.binaryArgs a t) k init rest fallback (.var 0) (.var 1)
      have e := Inputs.Test.termEq (Δ := Left.Register.modeAt 5 t ::
        Formula.imp (Left.Register.modeAt 4 t).neg (Left.Register.modeAt 5 t) :: Δ) (Path.binaryArgs a t)
        (Answer.Queue.computeFive k init rest fallback (.var 0) (.var 1))
      rw [code] at e
      exact move (eq.eqTrans e).symmEq h

end Vault
end Cross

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
