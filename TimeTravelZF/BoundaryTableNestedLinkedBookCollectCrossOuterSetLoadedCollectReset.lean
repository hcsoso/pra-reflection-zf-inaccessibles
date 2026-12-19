import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectLand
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

namespace Pin
open Service.Regular
def advanced (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table log labels shelf x : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let j := Term.unary .succ i
  Formula.conj (Batch.Mixed.Refill.result k pol g i x)
    (.conj (records (combined k) k init (Block.tickets k rest) (Block.updatesAt decide) scanner
        a j table log shelf labels)
      (Book.current k init rest decide a j labels log shelf))

def advance
    (old : Proof Δ (records (combined k) k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels))
    (prior : Proof Δ (Book.current k init rest decide a i labels log shelf))
    (sent : Proof Δ (Batch.Mixed.Refill.sent k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i x))
    (allow : Proof Δ (Frame.mayPin k (Batch.Mixed.now k (Block.policyAt k init rest decide)
      (SourceBudget.input k a) i).board x)) :
    Proof Δ (advanced k init rest decide scanner a i table log labels shelf x) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  have cur := Proof.conjLeft old
  have passed := Proof.conjLeft cur
  have active := Proof.conjLeft (Batch.Mixed.reached passed)
  have done := Batch.Mixed.Refill.fire passed active sent allow
  have reset := Proof.conjRight (Proof.conjRight done)
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight reset))
  have clk := Proof.conjRight cur
  have sync := Proof.conjRight clk
  have len := (Proof.conjLeft sync).eqTrans (mapOne Lists.size pages).symmEq
  have tape := (Labels.advancePlain (Proof.conjLeft clk) sent).eqTrans
    (Labels.fixed _ (mapOne Lists.size pages))
  have safe := rebase (b := (Batch.Mixed.now k pol g i).board) dst.board pages (Proof.conjRight sync)
  have store := Proof.conjRight old
  have book : Proof Δ (Book.holds k labels dst.log log shelf) := by
    refine Book.grow ?_ (fun h => h) (.conjLeft sync) (.conjRight (.conjRight active))
      (.conjRight store) prior
    intro A j u slot
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans slot
  exact .conjIntro done (.conjIntro (.conjIntro
    (.conjIntro (.conjLeft done) (.conjIntro tape (.conjIntro len safe))) (Records.reset store reset)) book)

def descend
    (old : Proof Δ (ready k init rest fallback scanner a i table log labels tape w shelf args vals certs f origin))
    (h : Proof Δ (arrived k init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    let g := SourceBudget.input k a
    let pol := policyAt k init rest fallback
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    Proof Δ (Service.Regular.descent k (header g).budget labels args certs f dst) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init rest fallback
  have data := Proof.conjLeft (Proof.conjLeft old)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have pending₀ := Proof.conjLeft h
  have pin := restoredPin (g := g) (policy := pol) (i := i) (.conjLeft (.conjRight data))
    deny (.conjLeft (.conjLeft pending₀)) reg
  have reply := Service.Regular.read (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pending₀)))) reg
  have allow := permission pin (Proof.conjLeft (Proof.conjRight reply))
  exact .conjIntro reply (.conjIntro pin (.conjIntro allow (Frame.descend _ _ allow)))

end Pin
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
