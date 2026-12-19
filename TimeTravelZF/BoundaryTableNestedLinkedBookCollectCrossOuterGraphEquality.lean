import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphBoard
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace GraphLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)

variable (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
include state

def equalAt (hit : Proof Δ (mem ctx (joinCode 0 d f))) :
    Proof Δ (Facts.equalPoints (snapshot k p b) (Facts.pt w d) (Facts.pt w f)) := by
  have data := Shelf.select (Proof.conjLeft state) hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have good := Proof.conjRight (Proof.conjLeft (Proof.conjRight state))
  have root := Unary.readTree (Proof.conjLeft data) (TreeCheck.select good hit)
  exact Facts.changeEq (mapTwo getDefault eq (ProofTree.leftField 0 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 0 _ _))
    (.impElim (.conjLeft (.conjLeft root)) (headEq _ _))

def deniedLive (hit : Proof Δ (mem ctx (Exit.neg (joinCode 0 d d)))) :
    Proof Δ (Facts.live (snapshot k p b) (Facts.pt w d)) := by
  have h := Shelf.fromContext (Proof.conjLeft state) hit
  have eq := Proof.conjLeft (Proof.conjLeft h)
  have caller := Proof.conjLeft (Proof.conjRight h)
  have walk := ObjectWalk.Reverse.flipValid (Proof.conjRight (Proof.conjRight (Proof.conjRight caller)))
  have cmp := Proof.conjLeft walk
  have pts := Facts.pairPoints (idx := 0) (by decide) cmp (headEq _ _)
  exact replaceBound (.refl _) (mapOne .succ (mapTwo getDefault eq.symmEq (ProofTree.leftField 0 d d)))
    (.conjLeft (.conjLeft pts))

def extendEquality (points : Proof Δ (Facts.equalPoints (snapshot k p b) (Facts.pt w d) (Facts.pt w f))) (edge : Proof Δ (boundedSame (snapshot k p b) (Facts.pt w d) (Facts.pt w f))) :
    let out := joinCode 0 d f
    let value := Cert.Vault.pathArg (n := n)
    Proof Δ (Synthesis.ready k N table p b log bound w
      (TreeScan.push out ctx) (TreeScan.push value xs) (TreeScan.push (atom w out value) cs) labels) := by
  have tail := Proof.conjRight state
  have chk := Proof.conjLeft tail
  exact .conjIntro (Shelf.insert (.conjLeft state) (ArithmeticLeaf.leaf (j := 0) (by decide)))
    (.conjIntro (.conjIntro
      (Physical.add (.conjLeft chk) (Physical.leaf (by decide) (Physical.equality edge)))
      (TreeCheck.add (.conjRight chk) (TreeCheck.leaf (q := 0) (by decide)
        (Facts.eqEntry _ points))))
      (Deep.add (.conjRight tail) (Deep.graphLeaf (j := 0) (by decide))))

omit state in
def protectEquality (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs)) :
    let out := joinCode 0 d f
    let value := Cert.Vault.pathArg (n := n)
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push out ctx)
      (TreeScan.push value xs) (TreeScan.push (atom w out value) cs)) :=
  Vault.includeHead old
    (MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 0) (j := 1) (by decide))
      (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro
        (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide))))))
    (packet Left.ReserveCheck.packetGuard (by decide)) (packet (Check.packetGuard k) (by decide))


end GraphLeaf
end Numeric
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
