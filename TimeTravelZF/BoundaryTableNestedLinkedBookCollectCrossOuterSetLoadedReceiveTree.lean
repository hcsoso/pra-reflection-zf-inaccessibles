import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedResume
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

variable {args vals certs origin : Term n} {fallback : Program 3}

/-- The two reserve tests can be delivered before deciding which
boundary request was made. This also works for a denial whose own
address has not been classified. -/
def deliveredChecks
    (old : Proof Δ (Branch.guards k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i table log labels tape w shelf args vals certs))
    (h : Proof Δ (pending k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (pos : Proof Δ (mem args f)) :
    let g := SourceBudget.input k a
    let N := (header g).budget
    let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    Proof Δ (.conj (Left.ReserveCheck.delivered k N args certs f dst)
      (Check.delivered k N args certs f dst)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  have landed := Proof.conjLeft h
  have link := Proof.conjLeft landed
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight landed))
  have matched := Proof.conjLeft (Proof.conjRight data)
  have paid := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight old)))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight paid))
  have tests := Proof.conjRight rows
  exact .conjIntro
    (Left.ReserveCheck.deliver (policy := pol) (g := g) (i := i) (.conjLeft tests) pos link matched)
    (Check.deliver (policy := pol) (g := g) (i := i) (.conjRight tests) pos link matched)

open TreeScan.ClosedUse (form)
open Path.Retain

def denialChecks (d₀ : Request) (G : TagReturn.Guard)
    (kind : Proof Δ (identifies d₀ f (Annotation.frame t)))
    (old : Proof Δ (Check.Cells.tree G s (ProofTree.Context.resume t) f x c)) :
    Proof Δ (Check.Cells.tree G s (receiverFrame t x)
      (Exit.neg (form (matrix d₀))) (rhs (rhs x)) (rhs (lhs c))) := by
  have shape := (Proof.conjRight kind).eqTrans (openBody d₀)
  have obj := Parametric.object (Parametric.relabel (.refl _) shape (.refl _) old)
  exact .conjRight (Answer.PreserveRows.split (G := G) (.conjRight (.conjRight obj)))

def strengthen (d₀ : Request)
    (old : Proof Δ (Branch.guards k (Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback))
      a i table log labels tape w shelf args vals certs))
    (act : Proof Δ (opened d₀ k init rest fallback scanner a i table log labels w shelf args certs f origin))
    (pos : Proof Δ (mem args f)) :
    let g := SourceBudget.input k a
    let N := (header g).budget
    let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
    let dst := Batch.Mixed.now k pol g (.unary .succ i)
    let x := valueAt k N args certs f
    let c := Shelf.returnedTree k N args certs f
    Proof Δ (Loaded.valid k N table dst.log dst.board log labels tape
      (receiverFrame (note (selectedKey args certs f)) x)
      (Exit.neg (form (matrix d₀))) (rhs (rhs x)) (rhs (lhs c))) := by
  have both := deliveredChecks old (Proof.conjLeft act) pos
  have info := Proof.conjRight (Proof.conjRight act)
  have kind := Proof.conjLeft info
  have challenge₀ := Proof.conjRight (Proof.conjRight info)
  have cert := Proof.conjRight (Proof.conjRight challenge₀)
  have archive := Proof.conjLeft cert
  exact .conjIntro archive (.conjIntro (.conjRight cert)
    (.conjIntro (Mobile.negative (Links.formulaEq (.refl _)) archive)
    (.conjIntro (denialChecks d₀ Left.ReserveCheck.packetGuard kind (.conjLeft both))
      (denialChecks d₀ (Check.packetGuard k) kind (.conjRight both)))))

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
