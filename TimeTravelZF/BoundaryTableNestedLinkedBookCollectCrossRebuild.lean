import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossKeep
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
namespace Answer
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

open Path.Retain

def rebuildMobile (phys : Proof Δ (Ledger.Floyd.physical (snapshot k p b)))
    (color : Proof Δ (Color.coherent (snapshot k p b)))
    (matched : Proof Δ (PhysicalReturn.matchAt (snapshot k p b) y v f f))
    (old : Proof Δ (mobile k N table p b log labels tape y f x c)) :
    Proof Δ (mobile k N table p b log labels tape v f x (Path.Retain.rebuild .zero v f x c .zero y f)) := by
  have tree := Proof.conjLeft (Proof.conjLeft old)
  have guards := Proof.conjRight (Proof.conjLeft old)
  have dir := Proof.conjIntro (Proof.conjIntro phys color) (Proof.conjRight matched)
  have deep := ReturnChecks.preserve (key := .zero) (t := .zero) (h := .zero)
    (ArithmeticReturn.policyAt (Nested.test k)) dir tree (Proof.conjRight guards)
  exact .conjIntro (.conjIntro (PhysicalReturn.rebuildValid matched tree)
    (.conjIntro (Returning.transfer phys color matched tree (.conjLeft guards)) deep))
    (MobilePair.Bind.transfer phys color matched tree (.conjRight old))

def relocateMatch (eq : Proof Δ (.eq s t)) (old : Proof Δ (PhysicalReturn.matchAt t y v f f)) :
    Proof Δ (PhysicalReturn.matchAt s y v f f) := by
  have data := Proof.conjRight old
  have tail := Proof.conjRight data
  exact .conjIntro (Nested.Restore.closedAt eq (.conjLeft old)) (.conjIntro (.conjLeft data)
    (.conjIntro (.conjLeft tail) (Nested.Restore.switchBoard eq.symmEq (.conjRight tail))))

def rebuildAt (B a d pivot j z : Term n)
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq U (Merge.output k (debit b) B (Travel.fields a d pivot j z))))
    (id : Proof Δ (Identity.coherent k U))
    (matched : Proof Δ (PhysicalReturn.matchAt
      (snapshot k (savedPage p (debit b)) (Merge.output k (debit b) B (Travel.fields a d pivot j z))) y v f f))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (old : Proof Δ (mobile k N table p b log labels tape y f x c)) :
    Proof Δ (mobile k N table P U log (snoc labels .zero) (snoc tape .zero) v f x
      (Path.Retain.rebuild .zero v f x c .zero y f)) := by
  have eq := Paste.viewEq k pages boardEq
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))
  have phys := Ledger.Floyd.physicalAt (s := snapshot k P U)
    (len.eqTrans (Paste.sizeEq _ _ _ _ _)) (diag.eqTrans (Paste.diagramEq _ _ _ _ _))
  have color := Projection.coherent (Prefix.Check.dotsEq (archive k P) k U)
    (mapOne .leftCode (Prefix.Check.graphEq (archive k P) k U)) id
  have shifted := Left.relocate pages boardEq (stay B a d pivot j z sync old)
  exact rebuildMobile phys color (relocateMatch eq matched) shifted

def movedMatrix (k : Nat) (b t u y x c : Term n) :=
  let w := Annotation.frame t
  let f := matrix w
  Path.Retain.rebuild .zero (newEnv k b w u y) f x c .zero (oldEnv t u y) f

def restoreMatrix
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq B (joined k N p b (Annotation.frame t))))
    (id : Proof Δ (Identity.coherent k B))
    (matched : Proof Δ (relationAt k N p b t u y))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (old : Proof Δ (mobile k N table p b log labels tape (oldEnv t u y) (matrix (Annotation.frame t)) x c)) :
    Proof Δ (mobile k N table P B log (snoc labels .zero) (snoc tape .zero)
      (newEnv k b (Annotation.frame t) u y) (matrix (Annotation.frame t)) x (movedMatrix k b t u y x c)) :=
  rebuildAt _ _ _ _ _ _ pages boardEq id matched sync old

end Answer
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
