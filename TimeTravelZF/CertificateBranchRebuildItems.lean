import TimeTravelZF.CertificateBranchReplyLeftFirstReserve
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

variable {beforeRow afterRow : Row n}

def resumedItems (k : Nat) (N table log labels tape shelf ctx cs f : Term n) (dst : Row n) :=
  let z := selectedKey ctx cs f
  ArithmeticSeed.rows k N table dst.log dst.board log labels tape (Shelf.target ctx cs f)
    (TreeScan.push (Shelf.source z) (savedCtx z))
    (TreeScan.push (valueAt k N ctx cs f) (savedXs z))
    (TreeScan.push (Shelf.returnedTree k N ctx cs f) (savedTrees shelf z))

def rebuildItems
    (old : Proof Δ (ArithmeticSeed.rows k (header g).budget table beforeRow.log beforeRow.board
      log labels tape w ctx xs cs))
    (saved : Proof Δ (Service.Least.Drawing.stored k (header g).budget table afterRow.log labels log shelf))
    (vault : Proof Δ (Vault.Scan.holds k labels tape afterRow.log log shelf))
    (len : Proof Δ (.eq (size labels) (size afterRow.log)))
    (neg : Proof Δ (mem ctx (Exit.neg f))) (pos : Proof Δ (mem ctx f))
    (run : Proof Δ (Selected.physicalReturn k g (selectedKey ctx cs f) beforeRow afterRow)) :
    Proof Δ (resumedItems k (header g).budget table log labels tape shelf ctx cs f afterRow) := by
  let z := selectedKey ctx cs f
  have rows := Proof.conjLeft old
  have checks := Proof.conjRight old
  have chk := Proof.conjLeft checks
  have deep := Proof.conjLeft (Proof.conjRight checks)
  have guards := Proof.conjRight (Proof.conjRight checks)
  have pair := Proof.conjRight guards
  have found := Shelf.fromContext rows neg
  have raw := Proof.conjRight found
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft raw)))
  have slot := Proof.conjLeft (Proof.conjRight hit)
  have tail := Store.lookup (z := z) (Proof.conjLeft saved) slot
  have book := Book.lookup (z := z) (Proof.conjLeft (Proof.conjRight saved)) slot
  have cells := Vault.Scan.lookup (z := z) vault slot
  have id := Proof.conjRight (Proof.conjRight (Proof.conjLeft run))
  have result := Selected.arriveRows raw (Proof.conjLeft found) run hit tail
  have matched := Proof.conjLeft result
  have base := Tail.thawAtRows raw run hit tail len id book
  have stored := Vault.thawAtRows raw run hit tail len id book cells
  have top := Returning.deliverRows rows chk neg pos run matched
  have hist := ArithmeticReturn.deliverRows rows
    (.conjIntro (.conjRight (.conjRight saved)) deep) neg pos run matched
  have mobile := MobilePair.Bind.deliverRows rows
    (.conjIntro (TreeCheck.select (.conjRight chk) pos)
      (Vault.select (.conjLeft guards) pos)) neg pos run matched
  have left := Left.ReserveCheck.deliverRows (.conjLeft pair) pos run matched
  have right := Check.deliverRows (.conjRight pair) pos run matched
  have full := Vault.includeHead stored (.conjRight mobile) left right
  have cert := Proof.conjRight top
  exact .conjIntro (Shelf.insert (Proof.conjRight result) (Proof.conjLeft top))
    (.conjIntro (.conjIntro (Ledger.Physical.add (.conjLeft base) (.conjLeft cert))
      (TreeCheck.add (.conjRight base) (.conjRight cert)))
      (.conjIntro (.conjRight hist) full))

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
