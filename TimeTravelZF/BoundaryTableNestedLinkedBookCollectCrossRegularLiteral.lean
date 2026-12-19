import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularDenial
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain

def condition (k : Nat) (labels tape s u v m : Term n) :=
  Formula.imp (.eq (Ledger.flagAt s v) .zero)
    (.imp (.eq (hd (Ledger.nameAt labels s v)) .one) (MobilePair.strong k s tape (size tape) u v m))

def reindex (left : Proof Δ (.eq i u)) (right : Proof Δ (.eq j v))
    (old : Proof Δ (condition k labels tape s i j m)) :
    Proof Δ (condition k labels tape s u v m) := by
  have pt := mapTwo getDefault (Proof.refl (Travel.dots s)) right
  refine Seal.mapAt (mapOne .leftCode pt)
    (mapTwo getDefault (.refl labels) (mapOne .leftCode (mapOne .rightCode pt))) old ?_
  intro A B h
  exact MobilePair.change (PRA.under A (PRA.under B left)) (PRA.under A (PRA.under B right)) (.refl _) h

def keep (P : Ledger.Stay.Prefix s t) (D : Track.Batch.Directed s t)
    (E : Ledger.Extends labels L) (T : Ledger.Extends tape H)
    (lt : Proof Δ (Internal.lower (size H) (size tape)))
    (sync : Proof Δ (Ledger.Stay.synced labels s))
    (pos : Proof Δ (Internal.lower (size (Travel.dots s)) (.unary .succ v)))
    (h : Proof Δ (condition k labels tape s u v m)) :
    Proof Δ (condition k L H t u v m) := by
  have rel := Ledger.Stay.rel P pos
  have fit := Ledger.nameBound (Proof.conjLeft sync) (Proof.conjRight sync) pos
  have same := (Inputs.value (E (Inputs.available fit))).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Proof.conjRight rel))
  refine Seal.mapAt (.conjLeft rel) same h ?_
  intro B C old
  exact .conjIntro (Seal.extend T (PRA.under B (PRA.under C lt))
    (Seal.preserve P D (.conjLeft old))) (.conjRight old)

def literal (tree : Proof Δ (Parametric.valid ρ N p s log w (joinCode 1 i j) m c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c))
    (left : Proof Δ (.eq (Facts.pt w i) u)) (right : Proof Δ (.eq (Facts.pt w j) v)) :
    Proof Δ (condition k labels tape s u v m) := by
  have L := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.leftField 1 i j)).eqTrans left
  have R := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.rightField 1 i j)).eqTrans right
  exact reindex L R (.impElim (.conjLeft (MobilePair.Tree.read tree ok)) (headEq _ _))

def atom (left : Proof Δ (.eq (Facts.pt w i) u)) (right : Proof Δ (.eq (Facts.pt w j) v))
    (old : Proof Δ (condition k labels tape s u v m)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s (Depth.atom w (joinCode 1 i j) m)) := by
  have L := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.leftField 1 i j)).eqTrans left
  have R := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.rightField 1 i j)).eqTrans right
  exact MobilePair.Tree.make _ _ (.conjIntro (.impIntro (PRA.under _ (reindex L.symmEq R.symmEq old)))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (ProofTree.inactive (by decide)))))

def extract (tree : Proof Δ (Parametric.valid ρ N p s log w (tagTerm 10 Seal.Regular.matrix) x c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c))
    (reps : Proof Δ (.eq (Env.obj w) (TreeScan.push a (TreeScan.push y .zero)))) :
    Proof Δ (condition k labels tape s (lhs x) a (lhs (rhs x))) := by
  have body := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have kids := Proof.conjRight (Parametric.split body)
  have tr := Proof.impElim (.conjLeft (.conjRight (.conjRight (MobilePair.Tree.read tree ok)))) (headEq _ _)
  have v := Proof.impElim (.conjLeft (.conjRight (MobilePair.Tree.read body tr))) (headEq _ _)
  have eq := Seal.Regular.points (lhs x) reps
  exact literal (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
    (.conjLeft v) (.conjLeft eq) (.conjLeft (.conjRight eq))

end Refill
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
