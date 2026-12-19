import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossHandoff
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

def params (labels tape s : Term n) := pair (pair labels tape) (pair (size tape) s)
def test (k : Nat) : Program 2 :=
  (paramCourse (MobilePair.Tree.step k)).apply₂
    (Program.rightCode.apply₁ (Program.rightCode.apply₁ (.proj 0))) (.proj 1)

def aligned (k : Nat) (labels tape s ctx xs cs : Term n) :=
  Inputs.aligned (test k) (params labels tape s) ctx xs cs

def testEq (k : Nat) (labels tape s f x c : Term n) :
    Proof Δ (.eq (.binary (test k) (pair f (pair x c)) (params labels tape s))
      (MobilePair.Tree.value k labels tape (size tape) s c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (params labels tape s)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse (MobilePair.Tree.step k)) _ _ ts
    (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def add (old : Proof Δ (aligned k labels tape s ctx xs cs))
    (h : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c)) :
    Proof Δ (aligned k labels tape s (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) :=
  Inputs.extend old ((testEq _ _ _ _ _ _ _).eqTrans h)

def select (old : Proof Δ (aligned k labels tape s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s (Inputs.pick ctx cs f)) :=
  (testEq _ _ _ _ _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))

def preserve (D : Ledger.Stay.Prefix (rise s) (rise t))
    (E : Ledger.Extends (rise labels) (rise L))
    (B : Track.Batch.Directed (rise s) (rise t))
    (T : Ledger.Extends (rise tape) (rise H))
    (le : Proof Δ (Internal.lower (size H) (size tape)))
    (old : Proof Δ (Parametric.Checked.checks ρ N p s log y ctx xs cs))
    (sync : Proof Δ (Ledger.Stay.synced labels s))
    (guard : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (cells : Proof Δ (aligned k labels tape s ctx xs cs)) :
    Proof Δ (aligned k L H t ctx xs cs) := by
  refine Inputs.build (.conjLeft cells) (.conjLeft (.conjRight cells)) (.impIntro ?_)
  exact (testEq _ _ _ _ _ _ _).eqTrans (MobilePair.Keep.preserve D E B T
    (.conjLeft (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    (.conjIntro (PRA.under _ sync) (.conjIntro (PRA.under _ le)
      ((testEq _ _ _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ cells) assumeEq))))
    ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))

def checked (k : Nat) (labels tape s y ctx xs cs : Term n) :=
  Formula.conj (aligned k labels tape s ctx xs cs)
    (.conj (Left.ReserveCheck.rows s y ctx xs cs) (Check.rows k s y ctx xs cs))

def includeHead (old : Proof Δ (checked k labels tape s y ctx xs cs))
    (h : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c))
    (l : Proof Δ (Left.ReserveCheck.tree s y f x c))
    (r : Proof Δ (Check.tree k s y f x c)) :
    Proof Δ (checked k labels tape s y (TreeScan.push f ctx) (TreeScan.push x xs) (TreeScan.push c cs)) :=
  .conjIntro (add (.conjLeft old) h) (.conjIntro
    (Left.ReserveCheck.insert (.conjLeft (.conjRight old)) l)
    (Check.insert (.conjRight (.conjRight old)) r))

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
