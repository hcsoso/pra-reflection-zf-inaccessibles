import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectExit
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

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Path.Retain

def returnedAt (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let E := emitCode k rest
  let D := updateCode k fallback
  let pol := policyAt k init rest fallback
  let j := Term.unary .succ i
  let next := Term.unary Schedule.selectCode (Control.resumeState k g args certs f log shelf)
  Formula.conj (landedAt k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) E)
      (Service.update k D) scanner a i table log labels w shelf f (selectedKey args certs f))
    (.eq (Block.queued k init (Service.emitAt k E) (Service.update k D) g j)
      (.ternary Prepare.router g (Batch.Mixed.reg k pol g j) next))

def trip (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey args certs f))))) :
    Proof Δ (returnedAt k init rest fallback scanner a i table log labels w shelf args certs f) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let E := emitCode k rest
  let D := updateCode k fallback
  have data := Proof.conjLeft (Proof.conjLeft old)
  have records₀ := Proof.conjLeft data
  have rows := Proof.conjLeft (Proof.conjRight data)
  have book := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have fields := Proof.conjRight (Proof.conjRight old)
  have grade := Proof.conjLeft fields
  have neg := Proof.conjLeft (Proof.conjRight fields)
  have request := Proof.conjRight (Proof.conjRight (Proof.conjRight fields))
  have src := suppliedChange request
    ((mapThree .ifZero (.impElim (zeroCases _) nz) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
  let Q := Formula.eq (Block.queued k init (Service.emitAt k E) (Service.update k D) g i)
    (Control.callState args certs f log shelf)
  refine TreeScan.Orient.split Q ?_ ?_
  · have q : Proof (Q :: Δ) Q := assumeEq
    have out := (Proof.conjRight (Controller.output q)).eqTrans
      (Returning.route k (switchAt 9 (Dispatch.nextTag 8) D) _ _ _ args certs f log shelf)
    have passed := PRA.under Q (Proof.conjLeft (Proof.conjLeft records₀))
    have step := Returning.land q passed (.conjLeft (Batch.Mixed.reached passed)) (PRA.under _ grade)
      (PRA.under _ rows) (PRA.under _ neg)
    exact .conjIntro (Permit.fromLinked (.conjLeft (Returning.commands q)) step (PRA.under _ records₀)
      (PRA.under _ book) (PRA.under _ rows) (PRA.under _ neg)) out
  · have q := Proof.impElim (PRA.under Q.neg src) (.logical (.premise .zero))
    have out := (Proof.conjRight (Proof.conjRight q)).eqTrans
      (Returning.route k (switchAt 9 (Dispatch.nextTag 8) (.zero 3)) _ _ _ args certs f log shelf)
    let v := Batch.Mixed.reg k pol g i
    have passed := PRA.under Q.neg (Proof.conjLeft (Proof.conjLeft records₀))
    have cmd := Redirect.arrive (g := g) (i := i) (f := f) (ctx := args) (cs := certs)
      (cmd := Carrier.issue true k) q (Returning.emitEq k (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) (.zero 3)) _ _ _ _)
      ((Carrier.issueEq true k i v g args certs f log shelf).eqTrans
        (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Carrier.valueEq true) (.refl _))))
      passed (.conjLeft (Batch.Mixed.reached passed)) (PRA.under _ grade) (PRA.under _ rows) (PRA.under _ neg)
    have step := Permit.fromLinked (.conjLeft cmd) (.conjRight cmd) (PRA.under _ records₀)
      (PRA.under _ book) (PRA.under _ rows) (PRA.under _ neg)
    exact .conjIntro step out

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
end Outer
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
