import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectHandlerFirst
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

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

def ticket (rest : Program 3) := Opcode.choose (Lookup.program Unified.request Unified.catalog) rest

def continuation (k : Nat) (fallback : Program 3) :=
  Opcode.choose (Lookup.program (Unified.responseAt k) Unified.catalog) fallback

def through (test yes no alt : Program 3) (i v g : Term n)
    (eq : Proof Δ (.eq (.ternary no i v g) (.ternary alt i v g))) :
    Proof Δ (.eq (.ternary (Program.ifZero.apply₃ test yes no) i v g)
      (.ternary (Program.ifZero.apply₃ test yes alt) i v g)) := by
  let σ := TreeScan.input i v g
  exact (ternaryComp .ifZero test yes no σ (.refl _) (.refl _) eq).eqTrans
    (ternaryComp .ifZero test yes alt σ (.refl _) (.refl _) (.refl _)).symmEq

def commute (reg least head middle oldMiddle tail : Program 3) (i v g x : Term n) :
    let r := pair v (tagged 3 x)
    Proof Δ (.eq (.ternary (Service.Regular.Initial.choose reg
        (switchAt 20 head (switchAt 19 middle (Opcode.choose least tail)))) i r g)
      (.ternary (Service.Regular.Initial.choose reg (Opcode.choose least (switchAt 19 oldMiddle tail))) i r g)) := by
  refine through Service.Regular.Initial.test reg _ _ i _ g ?_
  refine (Dispatch.skip (j := 3) (a := 20) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 3) (a := 19) (by decide) _ _ _ _ _ _).eqTrans ?_
  exact (through Opcode.test least _ _ i _ g (Dispatch.skip (j := 3) (a := 19) (by decide) _ _ _ _ _ _)).symmEq

def send (k : Nat) (rest : Program 3) (i v g x : Term n) :
    let r := pair v (tagged 3 x)
    Proof Δ (.eq (.ternary (Block.tickets k (Service.emitAt k (emitCode k (ticket rest)))) i r g)
      (.ternary (Block.tickets k (Forward.issuing k rest)) i r g)) := by
  let E := Call.minEmit k (LocalPair.dispatchAt k (Driver.dispatch k))
  let T := switchAt 20 Block.roofTicket (Driver.tailAt k (ticket rest))
  let book := Lookup.program Unified.request Unified.catalog
  exact (Service.Regular.Initial.emit3 k E T i v g x).eqTrans
    ((commute Service.Regular.Initial.reset book Block.roofTicket (Driver.emitTripAt k) (Driver.emitTripAt k) rest i v g x).eqTrans
      (Service.Regular.Initial.emit3 k (Call.minEmit k (Driver.dispatch k))
        (Opcode.choose book (Driver.tailAt k rest)) i v g x).symmEq)

def reply (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    let r := pair v (tagged 3 x)
    Proof Δ (.eq (.ternary (Block.updatesAt (Service.update k (updateCode k (continuation k fallback)))) i r g)
      (.ternary (Block.updatesAt (Forward.respond k fallback)) i r g)) := by
  let D := Call.minReply k (LocalPair.routes k)
  let T := switchAt 20 Thin.pop (CounterReturn.Next.resumeAt k (continuation k fallback))
  let book := Lookup.program (Unified.responseAt k) Unified.catalog
  exact (Service.Regular.Initial.reply3 k D T i v g x).eqTrans
    ((commute Service.Regular.Initial.hold book Thin.pop (CounterReturn.Next.reply k) (Answer.Queue.program k) fallback i v g x).eqTrans
      (Service.Regular.Initial.reply3 k (Call.minReply k (Driver.response k))
          (Opcode.choose book (decision k fallback)) i v g x).symmEq)

end OrdinaryRoute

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
