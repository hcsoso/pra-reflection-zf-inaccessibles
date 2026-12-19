import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphEquality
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

def sealAt (k : Nat) (labels tape s i j x : Term n) :=
  Formula.imp (.eq (Ledger.flagAt s j) .zero)
    (.imp (.eq (hd (Ledger.nameAt labels s j)) .one) (MobilePair.strong k s tape (size tape) i j x))

def sealReindex (left : Proof Δ (.eq i a)) (right : Proof Δ (.eq j d))
    (old : Proof Δ (sealAt k labels tape s i j x)) : Proof Δ (sealAt k labels tape s a d x) :=
  Seal.mapAt (Proof.conjLeft (Ledger.reflex s right))
    (mapTwo getDefault (.refl _) (.conjRight (Ledger.reflex s right))) old
    (fun h => MobilePair.change (PRA.under _ (PRA.under _ left))
      (PRA.under _ (PRA.under _ right)) (.refl _) h)

def shiftLeft (closed : Proof Δ (Floyd.boardClosed s))
    (eq : Proof Δ (boundedSame s i a)) (old : Proof Δ (MobilePair.strong k s tape bound i j x)) :
    Proof Δ (MobilePair.strong k s tape bound a j x) := by
  have check := Proof.conjLeft old
  have tail := Proof.conjRight check
  have more := Proof.conjRight tail
  have both := Proof.conjLeft more
  have L := Proof.conjLeft both
  exact .conjIntro (.conjIntro (.conjLeft check) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjIntro (.conjIntro (.conjLeft L) (Floyd.sameTrans closed (.conjRight L) eq))
      (.conjRight both)) (.conjRight more)))) (.conjRight old)

def shiftRight (closed : Proof Δ (Floyd.boardClosed s))
    (eq : Proof Δ (boundedSame s j d)) (old : Proof Δ (MobilePair.strong k s tape bound i j x)) :
    Proof Δ (MobilePair.strong k s tape bound i d x) := by
  have check := Proof.conjLeft old
  have tail := Proof.conjRight check
  have more := Proof.conjRight tail
  have both := Proof.conjLeft more
  have R := Proof.conjRight both
  exact .conjIntro (.conjIntro (.conjLeft check) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjIntro (.conjLeft both)
      (.conjIntro (.conjLeft R) (Floyd.sameTrans closed (.conjRight R) eq))) (.conjRight more)))) (.conjRight old)

def sealLeft (board : Proof Δ (Floyd.physical s)) (eq : Proof Δ (boundedSame s a i))
    (old : Proof Δ (sealAt k labels tape s i j x)) : Proof Δ (sealAt k labels tape s a j x) :=
  Seal.mapAt (.refl _) (.refl _) old (fun h => shiftLeft (PRA.under _ (PRA.under _ (.conjLeft board)))
    (PRA.under _ (PRA.under _ (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) eq))) h)

def sealRight (board : Proof Δ (Floyd.physical s)) (eq : Proof Δ (boundedSame s d j))
    (rel : Proof Δ (Ledger.related s d s j))
    (old : Proof Δ (sealAt k labels tape s i j x)) : Proof Δ (sealAt k labels tape s i d x) :=
  Seal.mapAt (Proof.conjLeft rel).symmEq (mapTwo getDefault (.refl _) (Proof.conjRight rel).symmEq) old
    (fun h => shiftRight (PRA.under _ (PRA.under _ (.conjLeft board)))
      (PRA.under _ (PRA.under _ (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) eq))) h)

def sealRoof (flag : Proof Δ (.eq (Ledger.flagAt s j) .one)) :
    Proof Δ (sealAt k labels tape s i j x) :=
  .impIntro (.absurd (.impElim (.succNotZero .zero) ((PRA.under _ flag.symmEq).eqTrans assumeEq)))

def readSeal (state : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))
    (hit : Proof Δ (mem ctx (joinCode 1 d f))) :
    Proof Δ (sealAt k labels tape (snapshot k p b) (Facts.pt w d) (Facts.pt w f)
      (Inputs.pick ctx xs (joinCode 1 d f))) := by
  have data := Shelf.select state hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := MobilePair.Tree.read (Proof.conjLeft data) (Vault.select (.conjLeft old) hit)
  exact sealReindex (mapTwo getDefault eq (ProofTree.leftField 1 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 1 _ _)) (.impElim (.conjLeft root) (headEq _ _))

def protectMember (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs))
    (guard : Proof Δ (sealAt k labels tape s (Facts.pt w d) (Facts.pt w f) x)) :
    let out := joinCode 1 d f
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push out ctx)
      (TreeScan.push x xs) (TreeScan.push (atom w out x) cs)) :=
  Vault.includeHead old
    (MobilePair.Tree.make _ _ (.conjIntro (.impIntro (PRA.under _ (sealReindex
      (mapTwo getDefault (.refl _) (ProofTree.leftField 1 d f).symmEq)
      (mapTwo getDefault (.refl _) (ProofTree.rightField 1 d f).symmEq) guard)))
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
