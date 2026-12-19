import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLegacyLeft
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

namespace SetCalls
open Collection.Service (modeCode modeEq)

open Shelf (liveTree returnedTree)

def guardLeft
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (routes : Proof Δ (routesAt k (policyAt k init rest fallback) a i labels args certs f))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))) :
    let g := SourceBudget.input k a
    let pol := policyAt k init rest fallback
    let src := Batch.Mixed.now k pol g (.unary .succ i)
    let z := selectedKey args certs f
    let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
    let c := returnedTree k (header g).budget args certs f
    Proof Δ (Check.combined k pol a (Ordinary.bump 2 i) tape (MobilePair.Left.positiveEnv x)
      (MobilePair.Left.formulas z) (MobilePair.Left.arguments k src z x c) (MobilePair.Left.proofs k src z x c)) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  have packed := Proof.conjLeft old
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjLeft packed))
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have raw := Nested.denial (Proof.conjLeft (Shelf.select rows deny))
  have pending := Proof.conjLeft h
  have link := Proof.conjLeft (Proof.conjLeft pending)
  have safe := MobilePair.Left.modeThree routes test
  have point := restorePoint raw link safe
  have both := Proof.conjLeft (joinLeft old h routes test)
  have bank := Proof.conjRight (Proof.conjRight (Proof.conjLeft both))
  have eqs := Proof.conjRight (Proof.conjRight (Proof.conjRight both))
  have pages := Proof.conjLeft eqs
  have board := Proof.conjLeft (Proof.conjRight eqs)
  have info := MobilePair.Left.unpack (src := src) (z := z) (x := x) (c := c) bank
  have cmp := MobilePair.Left.align (src := src) safe point bank
  have guards := Proof.conjRight packed
  have tests := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight guards)))
  have item := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have checks := Proof.conjRight (Proof.conjRight (Proof.conjRight item))
  have cells0 := Proof.conjLeft tests
  have yes0 := MobilePair.Left.ReserveCheck.restoreSaved (src := src) (dst := dst) (z := z) (x := x) (c := c) pages board bank cells0
  have no0 := MobilePair.Left.ReserveCheck.restoreDenial (src := src) (dst := dst) (z := z) (x := x) (c := c) pages board cmp
    (.conjLeft info) (MobilePair.Left.ReserveCheck.insideLeft (z := z) safe (.conjLeft checks))
  have cells1 := Proof.conjLeft (Proof.conjRight tests)
  have yes1 := Check.restoreSaved (src := src) (dst := dst) (z := z) (x := x) (c := c) pages board bank cells1
  have no1 := Check.restoreDenial (src := src) (dst := dst) (z := z) (x := x) (c := c) pages board cmp
    (.conjLeft info) (Check.insideLeft (z := z) safe (.conjRight checks))
  exact .conjIntro
    (.conjIntro (Left.ReserveCheck.insert (Left.ReserveCheck.insert (Left.ReserveCheck.empty _ _) no0) yes0) cells0)
    (.conjIntro (Check.insert (Check.insert (Check.empty k _ _) no1) yes1) cells1)

end SetCalls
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
