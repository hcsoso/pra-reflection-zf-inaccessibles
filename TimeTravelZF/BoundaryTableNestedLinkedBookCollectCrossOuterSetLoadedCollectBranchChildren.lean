import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchUnary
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
open Annotation (consEq)

namespace Structural
open Path.Retain
set_option maxHeartbeats 600000
open Thin.Raise (tailTrees)

def narrow
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (restriction scanner x ctx)) :
    Proof Δ (register k init rest fallback scanner a table
      (narrowed i tape pc x log labels w shelf ctx xs cs)) := by
  let d := TreeScan.argument x
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have shape := Proof.conjLeft ok
  have sub := Proof.conjLeft (Proof.conjRight ok)
  have fit := WidthScan.keepPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  have out := pulse old (Thin.select _ _ _ _ _ _ shape)
  have cargo := Proof.conjLeft (Proof.conjLeft out)
  have guard := Proof.conjRight (Proof.conjLeft out)
  have post := Proof.conjRight out
  have move := Proof.conjLeft (Proof.conjRight post)
  have rows := Proof.conjLeft (Proof.conjRight cargo)
  have info := Proof.conjRight (Proof.conjRight cargo)
  have chk := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight info)
  have child := Unary.descend site shape move fit (.conjRight (.conjRight ok))
  refine Reentry.put (i := .unary .succ i) (tape := padLabels tape 2) (pc := pc) (x := lhs x)
    (log := log) (labels := padLabels labels 2) (w := w) (shelf := shelf)
    (ctx := d) (xs := (Reindex.subset ctx d xs))
    (cs := (Reindex.subset ctx d cs)) (.refl _) ?_
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft cargo)
    (.conjIntro (Shelf.restrict rows sub) (.conjIntro (.conjLeft info)
      (.conjIntro (Proof.conjIntro (Ledger.Physical.keep (.conjLeft chk) sub) (TreeCheck.keep (.conjRight chk) sub)) (Deep.restrict deep sub))))) (Outer.restrict guard sub))
    (.conjIntro (.conjLeft post) (.conjIntro child (.conjRight (.conjRight post))))

def unpack
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled unpackRule scanner x ctx)) :
    Proof Δ (register k init rest fallback scanner a table
      (unpaired i tape pc x log labels w shelf ctx xs cs)) := by
  let d := TreeScan.argument x
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have parts := unpackElim ok
  have shape := Proof.conjLeft parts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight parts))
  have fit := WidthScan.unpackPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  have out := pulse old (Thin.unpackCmd _ _ _ _ _ _ shape)
  have cargo := Proof.conjLeft (Proof.conjLeft out)
  have guard := Proof.conjRight (Proof.conjLeft out)
  have post := Proof.conjRight out
  have move := Proof.conjLeft (Proof.conjRight post)
  have rows := Proof.conjLeft (Proof.conjRight cargo)
  have info := Proof.conjRight (Proof.conjRight cargo)
  have chk := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight info)
  have child := Unary.descend site shape move fit (.conjRight (.conjRight parts))
  refine Reentry.put (i := .unary .succ i) (tape := padLabels tape 2) (pc := pc) (x := lhs x)
    (log := log) (labels := padLabels labels 2) (w := w) (shelf := shelf)
    (ctx := (TreeScan.push (fst d) (TreeScan.push (snd d) ctx))) (xs := (Schedule.splitRows ctx d xs))
    (cs := (Schedule.splitRows ctx d cs)) (.refl _) ?_
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft cargo)
    (.conjIntro (Thin.openPair rows hit) (.conjIntro (.conjLeft info)
      (.conjIntro (Unary.splitChecks rows chk hit) (ArithmeticReturn.split rows deep hit))))) (unpackGuards guard hit))
    (.conjIntro (.conjLeft post) (.conjIntro child (.conjRight (.conjRight post))))

def witness
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (ok : Proof Δ (TreeScan.enabled witnessRule scanner x ctx)) :
    Proof Δ (register k init rest fallback scanner a table
      (openedBinder i tape pc x log labels w shelf ctx xs cs)) := by
  let d := TreeScan.argument x
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have facts := Scan.witnessFacts ok
  have shape := Proof.conjLeft facts
  have hit := Links.memberBridge (Proof.conjLeft (Proof.conjRight facts))
  have pass := WidthScan.witnessPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  let y := Thin.Raise.witness ctx xs d
  let z := lhs y
  have len := (mapOne Lists.size (Proof.conjLeft (Env.extendEq (Δ := Δ) false w z))).eqTrans (sizeCons _ _)
  have out := pulse old (Thin.Raise.command _ _ _ _ _ _ shape)
  have cargo := Proof.conjLeft (Proof.conjLeft out)
  have guard := Proof.conjRight (Proof.conjLeft out)
  have post := Proof.conjRight out
  have move := Proof.conjLeft (Proof.conjRight post)
  have rows := Proof.conjLeft (Proof.conjRight cargo)
  have info := Proof.conjRight (Proof.conjRight cargo)
  have chk := Proof.conjLeft (Proof.conjRight info)
  have deep := Proof.conjRight (Proof.conjRight info)
  have opened := Thin.Raise.openWitness rows hit
  have child := Unary.descendWith (W := Env.extended false w z) site shape move
    (fun env => Env.objectLive env (.conjLeft opened))
    (WidthScan.change (.refl _) len.symmEq pass) (.conjRight (.conjRight facts))
  refine Reentry.put (i := .unary .succ i) (tape := padLabels tape 2) (pc := pc) (x := lhs x)
    (log := log) (labels := padLabels labels 2) (w := (Env.extended false w z)) (shelf := shelf)
    (ctx := (TreeScan.push d (imageOf Commute.targetLift ctx))) (xs := (TreeScan.push (rhs y) xs))
    (cs := (TreeScan.push (lhs (Thin.Raise.witness ctx cs d)) (tailTrees w z ctx xs cs))) (.refl _) ?_
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft cargo)
    (.conjIntro (Proof.conjRight opened) (.conjIntro (.conjLeft info)
      (.conjIntro (Unary.openChecks rows chk hit) (ArithmeticReturn.openWitness rows deep hit))))) (guardWitness rows guard hit))
    (.conjIntro (.conjLeft post) (.conjIntro child (.conjRight (.conjRight post))))

end Structural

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
