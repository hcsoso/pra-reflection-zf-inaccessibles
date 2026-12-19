import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnCode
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

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)


namespace Next
def onCounter : Program 3 :=
  (Test.code (Permit.test 9)).apply₁
    (Service.modeCode.apply₁ (Program.rightCode.apply₁ (Program.rightCode.apply₁ queuePart)))

def reply (k : Nat) : Program 3 := ifOne onCounter (program k) (Answer.Queue.program k)
def resumeAt (k : Nat) (fallback : Program 3) := switchAt 19 (reply k) fallback

def selectEq (i u v q g : Term n) :
    Proof Δ (.eq (.ternary onCounter i (pair u (tagged 18 (pair (pair v .zero) q))) g)
      (.unary (Test.code (Permit.test 9)) (.unary Service.modeCode q))) := by
  let σ := Generate.triple i (pair u (tagged 18 (pair (pair v .zero) q))) g
  have eq := (unaryComp .rightCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans (pairFields.right _ _)
  exact unaryComp _ _ σ (unaryComp Service.modeCode _ σ
    ((unaryComp .rightCode _ σ eq).eqTrans (pairFields.right _ _)))

def routed (k : Nat) (fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (Service.update k
      (LocalPair.respondLocal k (resumeAt k fallback)))) i (pair v (tagged 18 x)) g)
      (.ternary (reply k) i (pair v (tagged 18 x)) g)) := by
  refine (Dispatch.skip (j := 18) (a := 11) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 12) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 13) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 14) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 15) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 8) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 5) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 6) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 3) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 9) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 10) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 16) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 17) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 4) (by decide) _ _ _ _ _ _).eqTrans ?_
  refine (Dispatch.skip (j := 18) (a := 20) (by decide) _ _ _ _ _ _).eqTrans ?_
  exact Dispatch.hit 18 _ _ _ _ _ _

def computed (k : Nat) (fallback : Program 3) (i v u g args certs f log shelf origin : Term n)
    (kind : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 9))) :
    let q := Service.request v args certs f log shelf origin
    Proof Δ (.eq (.ternary (Block.updatesAt (Service.update k
      (LocalPair.respondLocal k (resumeAt k fallback)))) i (pair u (tagged 18 (pair (pair v .zero) q))) g)
      (answer k v g args certs f log shelf origin)) := by
  let q := Service.request v args certs f log shelf origin
  have mode := (Service.modeEq v args certs f log shelf origin).eqTrans kind
  change Proof Δ (.eq (.unary Service.modeCode q) (.numeral 9)) at mode
  rw [← Permit.plug] at mode
  have hit := (selectEq i u v q g).eqTrans ((Test.correct _ (QuantifierFree.eq _ _)).give mode)
  exact (routed k fallback _ _ _ _).eqTrans
    (Orient.selectYes hit (execute k i v u g args certs f log shelf origin))

end Next
end CounterReturn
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
